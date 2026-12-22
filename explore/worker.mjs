// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { message } from "./common.mjs";

const { url, name, kind, options } = workerData;
try {
  // This comes first, because it replaces timers and the like.
  const { explore } = await import(`./${kind}.mjs`);
  const module = await import(url);
  parentPort.postMessage(await explore(module[name], options));
} catch (error) {
  parentPort.postMessage({ verdict: "failed", text: `didn't run: ${message(error)}` });
}
