import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

// The tests run from more than one folder.
const load = (file) => import(pathToFileURL(resolve("cli/explore", file)));
const { explore } = await load("orders.js");
export const { unwatched } = await load("watch.js");

export const exploreImpl = (options) => (check) => () => explore(check, options);

export const anyTime = (name) => (run) => () => globalThis[Symbol.for("purs-prove.explorer")].anyTime(name, run);

export const setImmediate = (run) => () => void globalThis.setImmediate(run);
