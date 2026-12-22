// Seen from `output`.
import { explore } from "../../cli/explore/orders.js";
export { unwatched } from "../../cli/explore/watch.js";

export const exploreImpl = (options) => (check) => () => explore(check, options);

export const anyTime = (name) => (run) => () => globalThis[Symbol.for("purs-prove.explorer")].anyTime(name, run);

export const setImmediate = (run) => () => void globalThis.setImmediate(run);
