// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { message } from "./message.mjs";

const { url, name, kind, options } = workerData;
try {
  // This comes first, because it replaces timers and the like.
  const { explore } = await import(kind === "states" ? "./machine.mjs" : "./explorer.mjs");
  const loaded = await import(url);
  parentPort.postMessage(await explore(loaded[name], options, () => parentPort.postMessage({ kind: "busy" })));
} catch (error) {
  parentPort.postMessage({ kind: "broken", message: message(error) });
}
