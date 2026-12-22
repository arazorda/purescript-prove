// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { message } from "./common.mjs";

const { url, name, kind, options } = workerData;
try {
  // This comes first, because it replaces timers and the like.
  const { explore } = await import(`./${kind}.mjs`);
  const { unwatched } = kind === "orders" ? await import("./watch.mjs") : { unwatched: [] };
  const module = await import(url);
  const result = await explore(module[name], { ...options, skip: unwatched.length === 0 });
  if (unwatched.length > 0) result.text += `\n\nOrders that make no difference count too, because of the JavaScript in ${unwatched.join(", ")}`;
  parentPort.postMessage(result);
} catch (error) {
  parentPort.postMessage({ verdict: "failed", text: `didn't run: ${message(error)}` });
}
