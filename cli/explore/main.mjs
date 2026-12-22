// Runs checks, several at a time. Takes JSON like
// { output, samples, seed, checks: [{ module, name, kind, limit }] }, where the kind is "orders" or
// "states", and prints a { verdict, text } for each.
import { availableParallelism } from "node:os";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker } from "node:worker_threads";

const { output, samples, seed, checks } = JSON.parse(process.argv[2]);

const check = ({ module, name, kind, limit }) =>
  new Promise((done) => {
    const url = pathToFileURL(resolve(output, module, "index.js")).href;
    // What it prints would end up between the results.
    const worker = new Worker(new URL("./worker.mjs", import.meta.url), { workerData: { url, name, kind, options: { limit, samples, seed } }, stdout: true });
    worker.on("message", (result) => {
      done(result);
      worker.terminate();
    });
    worker.on("exit", () => done({ verdict: "failed", text: "the check stopped the process" }));
  });

const results = [];
const todo = checks.entries();
const work = async () => {
  for (const [i, c] of todo) results[i] = await check(c);
};
await Promise.all(Array.from({ length: Math.ceil(availableParallelism() / 2) }, work));
process.stdout.write(JSON.stringify(results));
