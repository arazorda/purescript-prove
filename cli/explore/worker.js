// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { message } from "./common.js";

const { url, name, kind, options } = workerData;

const inEveryState = async () => (await import(url))[name](options)();

const inEveryOrder = async () => {
  // These come first, because they replace timers and the like.
  const { explore } = await import("./orders.js");
  const { unwatched } = await import("./watch.js");
  const test = (await import(url))[name];
  const result = await explore(test, { ...options, skip: unwatched.length === 0 });
  if (unwatched.length > 0) result.text += `\n\nOrders that make no difference count too, because of the JavaScript in ${unwatched.join(", ")}`;
  return result;
};

try {
  parentPort.postMessage(await (kind === "orders" ? inEveryOrder() : inEveryState()));
} catch (error) {
  parentPort.postMessage({ verdict: "failed", text: `didn't run: ${message(error)}` });
}
