// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { explore, message } from "./explorer.mjs";

const { url, name, limit } = workerData;
try {
  const loaded = await import(url);
  parentPort.postMessage(await explore(loaded[name], limit, () => parentPort.postMessage({ kind: "busy" })));
} catch (error) {
  parentPort.postMessage({ kind: "broken", message: message(error) });
}
