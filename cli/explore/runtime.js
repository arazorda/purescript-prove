// Installed only inside an order worker, before importing the user's program.
import { format } from "node:util";
import { message } from "./common.js";

export function installRuntime(active, EVERYTHING, isGone) {
  const START_OF_TIME = Date.UTC(2000, 0, 1);
  const RealDate = Date;
  // The cell of each `Ref`.
  const refs = new WeakMap();


  const timer = (kind, run, after, args, every) => {
    // Node takes what doesn't fit for 1.
    const time = after > 2 ** 31 - 1 ? 1 : Math.max(0, Math.trunc(after) || 0);
    return active().add({ kind, label: `the ${every ? "interval" : "delay"} of ${time} ms is over`, after: time, every, run: () => run(...args) });
  };
  globalThis.setTimeout = (run, after, ...args) => timer("timer", run, after, args, false);
  globalThis.setInterval = (run, after, ...args) => timer("timer", run, after, args, true);
  globalThis.setImmediate = (run, ...args) => timer("immediate", run, 0, args, false);
  globalThis.clearTimeout = globalThis.clearInterval = globalThis.clearImmediate = (id) => active().remove(id);

  // Node can't go on after an error in one of these.
  const { nextTick } = process;
  process.nextTick = (run, ...args) => nextTick(() => active().guard(() => run(...args)));

  function FakeDate(...args) {
    if (!new.target) return new RealDate(FakeDate.now()).toString();
    return Reflect.construct(RealDate, args.length === 0 ? [FakeDate.now()] : args, new.target);
  }
  FakeDate.prototype = RealDate.prototype;
  Object.setPrototypeOf(FakeDate, RealDate);
  FakeDate.now = () => {
    active().touch(EVERYTHING, true);
    return START_OF_TIME + active().clock.read();
  };
  globalThis.Date = FakeDate;
  performance.now = () => Date.now() - START_OF_TIME;
  // The same numbers in each run.
  Math.random = () => {
    active().touch(EVERYTHING, true);
    active().random = (active().random * 48271) % 2147483647;
    return active().random / 2147483647;
  };
  for (const name of ["log", "info", "warn", "error", "debug"]) {
    console[name] = (...args) => active().story.push({ text: `logs ${JSON.stringify(format(...args))}` });
  }
  for (const name of ["uncaughtException", "unhandledRejection"]) process.on(name, (error) => active().end(`nothing catches "${message(error)}"`));

  globalThis[Symbol.for("purs-prove.explorer")] = {
    anyTime(name, done) {
      const run = active();
      const id = run.add({ kind: "step", label: name, run: done });
      return () => run.remove(id);
    },
    resource() {
      const run = active();
      run.touch("resource ids", true);
      return ++run.resources;
    },
    cell: (place) => active().cell(place),
    touch: (cell, writes) => active().touch(cell, writes),
    // These take what is, or may be, a `Ref`, and give it back.
    made(ref, place) {
      refs.set(ref, active().cell(place));
      return ref;
    },
    read(ref) {
      const cell = refs.get(ref);
      if (cell !== undefined) active().touch(cell, false);
      return ref;
    },
    write(ref) {
      active().touch(refs.get(ref) ?? EVERYTHING, true);
      return ref;
    },
    untilQuiet(done) {
      const run = active();
      const id = run.add({ kind: "quiet", label: "nothing else happens", run: done });
      return () => run.remove(id);
    },
    context: () => active().context,
    isGone: () => isGone(active().context),
    // Runs it as part of that. Does nothing if its process has crashed since.
    within(context, run) {
      if (context.process) active().touch(context.process.cell, false);
      if (isGone(context)) return;
      const before = active().context;
      active().context = context;
      try {
        run();
      } finally {
        active().context = before;
      }
    },
    crash(process) {
      active().touch(process.cell, true);
      active().touch(process.handlers, true);
      // Before anything else, as what follows can wake others in the same process.
      process.epoch++;
      for (const e of active().pending) if (e.context.process === process) active().remove(e.id);
      for (const run of process.crashed.splice(0)) run();
    },
    choose(name, shown) {
      if (shown.length === 0) {
        const error = `"${name}" has nothing to choose from`;
        active().end(error);
        throw new Error(error);
      }
      const labels = shown.map((s) => `${name}: ${s}`);
      active().touch(EVERYTHING, true);
      const taken = active().pickChoose(labels);
      active().story.push({ event: { label: labels[taken] } });
      return taken;
    },
    always(name, condition) {
      active().touch(EVERYTHING, true);
      active().conditions.push({ name, condition });
    },
  };

}
