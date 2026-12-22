// `purs-prove` puts this in place before it runs a check (see explore/orders.mjs).
const explorer = globalThis[Symbol.for("purs-prove.explorer")];

export const newProcessImpl = (name) => () => ({ name, crashed: [], cell: explorer.cell() });

export const nameOf = (process) => process.name;

export const later = (name) => (run) => () => explorer.anyTime(name, run);

export const inside = (process) => (task) => (run) => () => explorer.within({ who: `${process.name}, ${task}`, process }, run);

export const crashImpl = (process) => () => explorer.crash(process);

export const resumeHere = () => {
  const context = explorer.context();
  return (run) => () => explorer.within(context, run);
};

export const onCrash = (undo) => () => {
  const { process } = explorer.context();
  if (!process) return () => {};
  explorer.touch(process.cell, false);
  const run = () => undo();
  process.crashed.push(run);
  return () => {
    explorer.touch(process.cell, false);
    process.crashed = process.crashed.filter((r) => r !== run);
  };
};
