// `purs-prove` puts this in place before it runs a check (see explore/orders.mjs).
const explorer = globalThis[Symbol.for("purs-prove.explorer")];

export const anyTimeImpl = (name) => (done) => () => explorer.anyTime(name, done);

export const chooseImpl = (name) => (shown) => (options) => () => options[explorer.choose(name, shown)];

export const alwaysImpl = (name) => (condition) => () => explorer.always(name, condition);

export const untilQuietImpl = (done) => () => explorer.untilQuiet(done);
