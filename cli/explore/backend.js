// Has `purs-backend-es` make what checks need, from what `purs` made of it.
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { promisify } from "node:util";

// Those for which refs.js knows all the code that comes from JavaScript.
const versions = ["v1.4.3"];

const run = async (...args) => {
  try {
    return await promisify(execFile)("purs-backend-es", args, { maxBuffer: 1 << 28 });
  } catch (error) {
    // It comes in one file with very long lines, and Node shows the one that failed.
    const lines = (error.stderr ?? "").split("\n").filter((line) => line.length < 500);
    throw new Error(error.code === "ENOENT" ? "Can't find `purs-backend-es`. Install it in your project, or put it on the PATH" : `\`purs-backend-es\` failed\n${lines.join("\n").trim()}`);
  }
};

// Whether that is where this folder comes from. It never leaves this file out.
export const isFromBackend = (folder) => existsSync(join(folder, "runtime.js"));

export const unknownBackend = "not knowing which `purs-backend-es` made it";

// Returns the folder, and what there is for each check that keeps it from knowing what steps
// touch. Only takes the modules that the checks need, as others may not even compile.
export const build = async (output, checks, args) => {
  const modules = new Map();
  const nameOf = (parts) => parts.join(".");
  const load = (name) => {
    const file = join(output, name, "corefn.json");
    // Such as `Prim`.
    if (modules.has(name) || !existsSync(file)) return;
    const text = readFileSync(file, "utf8");
    const { decls, imports, modulePath } = JSON.parse(text);
    const resolved = resolve(modulePath);
    const values = new Map(decls.flatMap((d) => d.binds ?? [d]).map((d) => [d.identifier, d.expression]));
    modules.set(name, {
      text: text.replace(/"modulePath":"(?:[^"\\]|\\.)*"/, () => `"modulePath":${JSON.stringify(resolved)}`),
      foreign: resolved.replace(/\.purs$/, ".js"),
      values,
    });
    for (const { moduleName } of imports) load(nameOf(moduleName));
  };
  for (const { module } of checks) load(module);

  const { stdout, stderr } = await run("--version");
  const version = (stdout + stderr).trim();

  const hash = createHash("sha256");
  const feed = (value) => hash.update(String(Buffer.byteLength(value))).update(":").update(value).update("\0");
  feed(version);
  feed(JSON.stringify(args));
  for (let i = 0; i < args.length; i++) {
    const file = args[i] === "--directives" ? args[i + 1] : args[i].startsWith("--directives=") ? args[i].slice("--directives=".length) : undefined;
    if (file && existsSync(file)) {
      feed(file);
      feed(readFileSync(file));
    }
  }
  for (const name of [...modules.keys()].sort()) {
    const { text, foreign } = modules.get(name);
    feed(name);
    feed(text);
    if (existsSync(foreign)) feed(readFileSync(foreign));
  }
  const key = hash.digest("hex");

  const cache = join(output, ".prove");
  const to = join(cache, "es");
  const stamp = join(to, ".stamp");
  if (!(isFromBackend(to) && existsSync(stamp) && readFileSync(stamp, "utf8") === key)) {
    mkdirSync(cache, { recursive: true });
    const temporary = mkdtempSync(join(cache, "backend-"));
    const from = join(temporary, "corefn");
    const built = join(temporary, "es");
    try {
      for (const [name, { text }] of modules) {
        mkdirSync(join(from, name), { recursive: true });
        writeFileSync(join(from, name, "corefn.json"), text);
      }
      await run("build", "--corefn-dir", from, "--output-dir", built, ...args);
      if (!isFromBackend(built)) throw new Error("No runtime produced by purs-backend-es");
      writeFileSync(join(built, ".stamp"), key);
      if (existsSync(to)) renameSync(to, join(temporary, "old"));
      renameSync(built, to);
    } finally {
      rmSync(temporary, { recursive: true, force: true });
    }
  }

  // `ST` doesn't last longer than a step, except through this. Nothing is left of it afterwards.
  const lasts = ({ module, name }) => {
    const seen = new Set();
    const todo = [[module, name]];
    const uses = (node) => {
      if (Array.isArray(node)) return node.forEach(uses);
      if (node === null || typeof node !== "object") return;
      if (node.type === "Var" && node.value.moduleName) todo.push([nameOf(node.value.moduleName), node.value.identifier]);
      for (const key in node) if (key !== "annotation") uses(node[key]);
    };
    for (const [module, name] of todo) {
      if (module === "Control.Monad.ST.Global" && name === "toEffect") return true;
      const key = `${module}.${name}`;
      if (seen.has(key)) continue;
      seen.add(key);
      uses(modules.get(module)?.values.get(name));
    }
    return false;
  };
  const always = versions.includes(version) ? [] : [`\`purs-backend-es\` ${version}, which isn't tested (only ${versions.join(", ")} is)`];
  return { folder: to, unknown: checks.map((check) => [...always, ...(lasts(check) ? ["`toEffect` for `ST`"] : [])]) };
};
