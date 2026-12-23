// One invocation per request. Keep the logical check identity even when
// running a private declaration from the compiler's opened module.
import { readFileSync, renameSync, writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker } from "node:worker_threads";
import { build, isFromBackend, unknownBackend } from "./backend.js";
import { message } from "./common.js";

const failure = (text, reason = "execution-error") => ({ verdict: "failed", text, reason });

const check = ({ module, name, kind, limit }, folder, unknown, { backend, samples, seed, settings }) =>
  new Promise((done) => {
    const url = pathToFileURL(resolve(folder, module, "index.js")).href;
    const entry = name.replaceAll("'", () => backend ? "$p" : "$prime");
    const options = { limit, samples, seed, skip: settings.skip, replay: settings.replay };
    const worker = new Worker(new URL("./worker.js", import.meta.url), {
      workerData: { url, name: entry, kind, unknown, options }, stdout: true,
    });
    worker.stdout.resume();
    let settled = false;
    const finish = async (result) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      await worker.terminate();
      done(result);
    };
    const timer = settings.timeout && setTimeout(() => finish(failure("Worker timed out after " + settings.timeout + " ms", "timeout")), settings.timeout);
    worker.once("message", finish);
    worker.once("error", (error) => finish(failure("didn't run: " + message(error))));
    worker.once("exit", () => finish(failure("the check stopped the process")));
  });

try {
  const request = JSON.parse(readFileSync(0, "utf8"));
  const { output, backend, checks, id, settings } = request;
  const exports = new Map();
  const entries = checks.map((c) => {
    if (!exports.has(c.module)) exports.set(c.module, new Set(JSON.parse(readFileSync(resolve(output, c.module, "corefn.json"), "utf8")).exports));
    return exports.get(c.module).has(c.name) ? c : { ...c, module: "PursProveOpen." + c.module };
  });
  const { folder, unknown } = backend ? await build(output, entries, backend) :
    { folder: output, unknown: checks.map(() => isFromBackend(output) ? [unknownBackend] : []) };
  const results = [];
  // Start historically slow checks first. History is a scheduling hint only,
  // never a cached verdict. Keep result positions in discovery order.
  const history = resolve(output, ".prove", backend ? "times-es.json" : "times.json");
  let times;
  try {
    times = new Map(JSON.parse(readFileSync(history, "utf8")));
  } catch {
    times = new Map();
  }
  const key = (i) => checks[i].module + "." + checks[i].name;
  const cost = (i) => Number.isFinite(times.get(key(i))) ? times.get(key(i)) : 0;
  const todo = [...entries.entries()].sort(([i], [j]) => cost(j) - cost(i)).values();
  const work = async () => {
    for (const [i, c] of todo) {
      const start = performance.now();
      const r = await check(c, folder, unknown[i], request);
      times.set(key(i), Math.round(performance.now() - start));
      const reason = r.reason ?? r.verdict;
      if (!["checked", "sampled", "failed"].includes(r.verdict) || typeof r.text !== "string" ||
          (r.verdict === "failed" && !r.reason)) throw new Error("Malformed result for " + c.module + "." + c.name);
      results[i] = { ...r, reason, id, check: checks[i], replay: r.replay ?? null, discovered: r.discovered ?? 0, expanded: r.expanded ?? 0 };
    }
  };
  await Promise.all(Array.from({ length: Math.min(entries.length, settings.jobs) }, work));
  if (entries.length > 1) {
    try {
      const temp = history + "." + process.pid;
      writeFileSync(temp, JSON.stringify([...times]), { flag: "wx" });
      renameSync(temp, history);
    } catch {
      // Missing or unwritable history must not change a result.
    }
  }
  process.stdout.write(JSON.stringify(results));
} catch (error) {
  console.error(message(error));
  process.exitCode = 1;
}
