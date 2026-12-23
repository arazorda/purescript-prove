// `purs-prove` puts this in place before it runs a check (see explore/orders.js).
const explorer = globalThis[Symbol.for("purs-prove.explorer")];

export const newProcessImpl = (name) => () => ({
  name,
  crashed: [],
  handlers: explorer.cell("crash callbacks"),
  // How often it has crashed.
  epoch: 0,
  cell: explorer.cell("process"),
  blocked: new Map(),
  linkCell: explorer.cell("link"),
});

export const nameOf = (process) => process.name;

export const later = (name) => (run) => () => explorer.anyTime(name, run);

export const inside = (process) => (task) => (run) => () => explorer.within({ who: `${process.name}, ${task}`, process, epoch: process.epoch }, run);

export const outside = (run) => () => explorer.within({ who: "" }, run);

export const crashImpl = (process) => () => explorer.crash(process);

const bump = (from, to, delta) => {
  const next = (from.blocked.get(to) ?? 0) + delta;
  if (next > 0) from.blocked.set(to, next);
  else from.blocked.delete(to);
};

export const partitionImpl = (a) => (b) => () => {
  explorer.touch(a.linkCell, true);
  explorer.touch(b.linkCell, true);
  bump(a, b, 1);
  if (a !== b) bump(b, a, 1);
  const healCell = explorer.cell("heal");
  let healed = false;
  return () => {
    explorer.touch(healCell, false);
    if (healed) return;
    explorer.touch(healCell, true);
    healed = true;
    explorer.touch(a.linkCell, true);
    explorer.touch(b.linkCell, true);
    bump(a, b, -1);
    if (a !== b) bump(b, a, -1);
  };
};

export const linkTo = (target) => () => {
  const { process: from } = explorer.context();
  return () => {
    if (!from || !target) return false;
    explorer.touch(from.linkCell, false);
    explorer.touch(target.linkCell, false);
    return (from.blocked.get(target) ?? 0) > 0;
  };
};

export const resumeHere = () => {
  const context = explorer.context();
  return (run) => () => explorer.within(context, run);
};

export const onCrash = (undo) => () => {
  const { process } = explorer.context();
  if (!process) return () => {};
  explorer.touch(process.cell, false);
  if (explorer.isGone()) return () => {};
  const run = () => undo();
  explorer.touch(process.handlers, true);
  process.crashed.push(run);
  return () => {
    explorer.touch(process.cell, false);
    explorer.touch(process.handlers, true);
    process.crashed = process.crashed.filter((r) => r !== run);
  };
};

export const newResourceId = () => explorer.resource();
