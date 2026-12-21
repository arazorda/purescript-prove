// `purs-prove` puts this in place before it runs a check (see explore/worker.mjs).
const explorer = () => {
  const found = globalThis[Symbol.for("purs-prove.explorer")];
  if (!found) throw new Error("Proof.Concurrent only works in a check that purs-prove runs");
  return found;
};

export const anyTimeImpl = (name) => (done) => () => explorer().anyTime(name, done);

export const chooseImpl = (name) => (shown) => (options) => () => options[explorer().choose(name, shown)];

export const alwaysImpl = (name) => (condition) => () => explorer().always(name, condition);
