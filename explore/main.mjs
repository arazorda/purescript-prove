// Runs checks, several at a time. Takes one argument, JSON like
// { output, samples, seed, checks: [{ module, name, kind, limit }] }, where the kind is "orders" or
// "states", and prints one result per check.
import { availableParallelism } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker } from "node:worker_threads";

// A step that takes longer than this is taken to be an endless loop.
const PATIENCE = 20_000;

const { output, samples, seed, checks } = JSON.parse(process.argv[2]);

const check = ({ module, name, kind, limit }) =>
  new Promise((done) => {
    const url = pathToFileURL(resolve(join(output, module, "index.js"))).href;
    const worker = new Worker(new URL("./worker.mjs", import.meta.url), { workerData: { url, name, kind, options: { limit, samples, seed } } });
    let timer;
    const finish = (result) => {
      clearTimeout(timer);
      done(result);
      worker.terminate();
    };
    const wait = () => {
      clearTimeout(timer);
      timer = setTimeout(() => finish({ kind: "hangs" }), PATIENCE);
    };
    wait();
    worker.on("message", (m) => (m.kind === "busy" ? wait() : finish(m)));
    worker.on("error", (e) => finish({ kind: "broken", message: e?.message ?? String(e) }));
    worker.on("exit", () => finish({ kind: "broken", message: "the check stopped the process" }));
  });

const results = [];
const todo = checks.map((c, i) => ({ c, i }));
const work = async () => {
  for (let next; (next = todo.shift()); ) results[next.i] = await check(next.c);
};
await Promise.all(Array.from({ length: Math.max(1, Math.ceil(availableParallelism() / 2)) }, work));
process.stdout.write(JSON.stringify(results));
