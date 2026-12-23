import { execFile } from "node:child_process";
import { availableParallelism } from "node:os";
import { createHash, randomUUID } from "node:crypto";
import { mkdirSync, readFileSync, writeFileSync, renameSync, unlinkSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

// More of them at once would only use up the memory.
let free = Math.ceil(availableParallelism() / 2);
const waiting = [];
const children = new Set();
let interrupted = false;
const next = () => {
  while (!interrupted && waiting.length && free >= waiting[0].slots) {
    const job = waiting.shift();
    free -= job.slots;
    job.start();
  }
};

export const runImpl = (slots, program, args, input, fail, done) => {
  let child = null;
  let cancelled = false;
  let finished = false;
  const start = () => {
    if (cancelled) {
      free += slots;
      next();
      return;
    }
    child = execFile(program, args, { encoding: "utf8", maxBuffer: 1 << 28 }, (error, stdout, stderr) => {
      children.delete(child);
      if (interrupted) return;
      finished = true;
      child = null;
      free += slots;
      next();
      if (cancelled) return;
      // Anything but a number means that it didn't start, or that it was stopped.
      if (error && typeof error.code !== "number") fail(new Error(`Can't run ${program}: ${error.signal ?? error.message}`));
      else done({ status: error?.code ?? 0, stdout, stderr });
    });
    children.add(child);
    child.stdin?.on("error", () => {}).end(input);
  };
  const job = { slots, start };
  waiting.push(job);
  next();
  return () => {
    if (cancelled || finished) return;
    cancelled = true;
    const index = waiting.indexOf(job);
    if (index !== -1) {
      waiting.splice(index, 1);
      next();
    } else if (child) child.kill();
  };
};

// Seen from the bundle, which is in `cli/dist`.
export const cliFolder = fileURLToPath(new URL("..", import.meta.url));

export const joinPath = (parts) => path.join(...parts);

export const isInside = (folder) => (file) => {
  const rel = path.relative(path.resolve(folder), path.resolve(file));
  return rel !== "" && rel !== ".." && !rel.startsWith(`..${path.sep}`) && !path.isAbsolute(rel);
};

export const configure = (jobs) => () => (free = jobs || Math.ceil(availableParallelism() / 2));
export const digest = (value) => createHash("sha256").update(value).digest("hex");
export const newId = () => randomUUID();
let hits = 0;
export const cacheHit = () => { hits++; };
export const stats = () => ({ ms: Math.round(performance.now()), hits });

export const atomicWrite = (file) => (text) => () => {
  const temp = file + "." + randomUUID();
  writeFileSync(temp, text, { flag: "wx" });
  renameSync(temp, file);
};

// Cover compiler output, backend builds, workers and Lean. A crashed
// writer leaves a visible lock, never an automatic takeover of live output.
export const acquire = (output) => () => {
  const folder = path.join(output, ".prove");
  mkdirSync(folder, { recursive: true });
  const lock = path.join(folder, "writer.lock");
  try {
    writeFileSync(lock, String(process.pid), { flag: "wx" });
  } catch (error) {
    if (error.code !== "EEXIST") throw error;
    throw new Error("Output in use. Choose a separate --output or remove " + lock + " after verifying its process has stopped");
  }
  // Stop admitting jobs on interruption. Wait for child handles to close
  // before the exit hook releases the lock.
  const cancel = (signal) => {
    if (interrupted) return;
    interrupted = true;
    process.exitCode = signal === "SIGINT" ? 130 : 143;
    if (process.argv.includes("--json")) process.stdout.write(JSON.stringify({ success: false, reason: "cancelled", signal }) + "\n");
    for (const child of children) child.kill();
  };
  process.on("SIGTERM", cancel);
  process.on("SIGINT", cancel);
  const release = () => {
    process.off("SIGTERM", cancel);
    process.off("SIGINT", cancel);
    process.off("exit", release);
    unlinkSync(lock);
  };
  process.once("exit", release);
  return release;
};

// The live graph is always obtained from purs. A match lets us skip only
// the compiler invocation, never discovery, proof validation or execution.
export const compilation = (output) => (version) => (modules) => () => {
  const manifest = path.join(output, ".prove", "compilation.json");
  const read = (file) => {
    try {
      return readFileSync(file);
    } catch (e) {
      if (e.code === "ENOENT") return null;
      throw e;
    }
  };
  // Length-prefix every entry so missing files and empty files differ.
  function fingerprint(files) {
    const hash = createHash("sha256").update("corefn,docs,js:" + version);
    for (const file of files) {
      const contents = read(file);
      hash.update(JSON.stringify([file, contents?.length ?? null]));
      if (contents) hash.update(contents);
    }
    return hash.digest("hex");
  }
  const sources = (m) => fingerprint([m.path, m.path.replace(/\.purs$/, ".js")]);
  const artifacts = (m) => fingerprint(
    ["corefn.json", "docs.json", "index.js", "foreign.js", "externs.cbor"].map((file) => path.join(output, m.name, file))
  );
  const metadata = () => fingerprint([path.join(output, "package.json"), path.join(output, "cache-db.json")]);
  let cached;
  try {
    cached = JSON.parse(read(manifest));
  } catch (e) {
    if (!(e instanceof SyntaxError)) throw e;
  }
  let hit = cached?.metadata === metadata() && Object.keys(cached.modules ?? {}).length === modules.length;
  const inputs = modules.map(sources);
  for (const [i, m] of modules.entries()) {
    const previous = cached?.modules?.[m.name];
    if (previous?.input === inputs[i] && previous.output === artifacts(m)) continue;
    hit = false;
    // A restored timestamp can fool purs even when bytes changed. Missing
    // externs force it to rebuild that module and reconsider its dependents.
    if (previous) {
      const externs = path.join(output, m.name, "externs.cbor");
      if (read(externs)) unlinkSync(externs);
    }
  }
  return {
    hit,
    save: () => {
      const saved = Object.create(null);
      for (const [i, m] of modules.entries()) {
        if (sources(m) !== inputs[i]) throw new Error("Sources changed during compilation");
        saved[m.name] = { input: inputs[i], output: artifacts(m) };
      }
      atomicWrite(manifest)(JSON.stringify({ metadata: metadata(), modules: saved }))();
    },
  };
};
