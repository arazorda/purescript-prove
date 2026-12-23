// Runs one check in a thread of its own, so that checks don't share what modules keep.
import { parentPort, workerData } from "node:worker_threads";
import { message } from "./common.js";

const { url, name, kind, unknown, options } = workerData;

const load = async () => {
  const test = (await import(url))[name];
  if (typeof test !== "function") throw new Error("Missing compiled check export " + name + " in " + url);
  return test;
};
const inEveryState = async () => (await load())(options)();

const inEveryOrder = async () => {
  // These come first, because they replace timers and the like.
  const { explore } = await import("./orders.js");
  const { unwatched } = await import("./watch.js");
  const test = await load();
  const reasons = [...(unwatched.length > 0 ? [`the JavaScript in ${unwatched.join(", ")}`] : []), ...unknown];
  const result = await explore(test, { ...options, skip: options.skip && reasons.length === 0 });
  if (reasons.length > 0) result.text += `\n\nOrders that make no difference count too, because of ${reasons.join(" and ")}`;
  return result;
};

try {
  if (!["orders", "states"].includes(kind)) throw new Error("Unknown check kind");
  parentPort.postMessage(await (kind === "orders" ? inEveryOrder() : inEveryState()));
} catch (error) {
  parentPort.postMessage({ verdict: "failed", reason: "execution-error", text: `didn't run: ${message(error)}` });
}
