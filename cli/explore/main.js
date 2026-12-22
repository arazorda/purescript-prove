// Runs checks, several at a time. Takes JSON like
// { output, backend, samples, seed, checks: [{ module, name, kind, limit }] }, where the kind is
// "orders" or "states", and prints a { verdict, text } for each. `backend` is what to tell
// `purs-backend-es`, if the checks should run on what that makes.
import { availableParallelism } from "node:os";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker } from "node:worker_threads";
import { build, isFromBackend, unknownBackend } from "./backend.js";
import { message } from "./common.js";

const { output, backend, samples, seed, checks } = JSON.parse(process.argv[2]);

const asIs = () => ({ folder: output, unknown: checks.map(() => (isFromBackend(output) ? [unknownBackend] : [])) });

const check = ({ module, name, kind, limit }, folder, unknown) =>
  new Promise((done) => {
    const url = pathToFileURL(resolve(folder, module, "index.js")).href;
    // What it prints would end up between the results.
    const worker = new Worker(new URL("./worker.js", import.meta.url), { workerData: { url, name, kind, unknown, options: { limit, samples, seed } }, stdout: true });
    worker.on("message", (result) => {
      done(result);
      worker.terminate();
    });
    worker.on("exit", () => done({ verdict: "failed", text: "the check stopped the process" }));
  });

try {
  const { folder, unknown } = backend ? await build(output, checks, backend) : asIs();
  const results = [];
  const todo = checks.entries();
  const work = async () => {
    for (const [i, c] of todo) results[i] = await check(c, folder, unknown[i]);
  };
  await Promise.all(Array.from({ length: Math.ceil(availableParallelism() / 2) }, work));
  process.stdout.write(JSON.stringify(results));
} catch (error) {
  console.error(message(error));
  process.exitCode = 1;
}
