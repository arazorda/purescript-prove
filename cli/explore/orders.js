// Runs a program once for every order its steps can happen in. Each run starts from
// the beginning and is told which choices to make; after those it takes the first one
// each time, and notes what else it could have done.
//
// Two steps next to each other that touch nothing of the same make no difference the other
// way around, so only one of the two orders is tried. This is what is known as sleep sets
// (Godefroid, 1996): once everything that starts with a step has been tried, that step
// sleeps in the other branches until something touches what it does.
//
// Loading this replaces timers, the clock and random numbers, so it has to come before
// the code to check.
import { format } from "node:util";
import { Clock } from "./clock.js";
import { count, generator, message, numbered, shorten } from "./common.js";

const MAX_STEPS = 1000;
const START_OF_TIME = Date.UTC(2000, 0, 1);

const { setImmediate: realSetImmediate, Date: RealDate } = globalThis;

// Lets promises settle between two steps, and has Node report those that nobody handles.
// Going through the event loop does that too, but takes most of the time. This does nothing
// while a promise is being settled, so the search has to start from outside of one.
if (typeof process._tickCallback !== "function") {
  throw new Error("This version of Node doesn't have `process._tickCallback`, which the explorer needs");
}
const settle = () => process._tickCallback();

// What a step reads and writes: a Map from what it is to whether it writes.
const clash = (a, b) => a.has(EVERYTHING) || b.has(EVERYTHING) || [...a].some(([cell, writes]) => b.has(cell) && (writes || b.get(cell)));
const EVERYTHING = "everything";

class Run {
  clock = new Clock();
  pending = [];
  created = 0;
  // How many events have each label.
  labels = new Map();
  choices = [];
  story = [];
  fired = 0;
  conditions = [];
  // What went wrong, or "" once it has ended well.
  outcome = undefined;
  random = 1;
  // Whose code is running. What it starts belongs to the same one.
  context = { who: "" };
  // What the last step touched, and what the conditions read.
  touched = new Map();
  watched = new Map();
  cells = new Map();
  // Steps that need no trying until something clashes with them, and what they touch.
  asleep = new Map();

  // `given` are the choices to make, and `expected` those there were the last time.
  // `choose` picks one of so many when it isn't told what to take.
  constructor(given, expected, skip, choose = () => 0) {
    this.given = given;
    this.expected = expected;
    this.skip = skip;
    this.choose = choose;
  }

  end(outcome) {
    this.outcome = this.outcome || outcome;
  }

  // Has a name that is the same when the steps before come in another order. If two get the
  // same name, that only means that fewer steps are left out. Each place in the code counts
  // for itself, as some code only runs the first time, and what it makes may only look like
  // a `Ref`.
  cell(place = "") {
    const nth = this.cells.get(place) ?? 0;
    this.cells.set(place, nth + 1);
    return `${this.last?.id} ${place} ${nth}`;
  }

  touch(cell, writes) {
    this.touched.set(cell, writes || this.touched.get(cell) === true);
  }

  // Takes one of these. `options` are what they are called. `tried` is for what those that
  // were taken here touched, in this run and others.
  pick(options) {
    if (options.length === 1) return { taken: 0, tried: new Map() };
    const at = this.choices.length;
    const seen = options.join("\n");
    const before = at < this.given.length ? this.expected?.[at] : undefined;
    if (before && before.seen !== seen) this.end(UNREPEATABLE);
    const wanted = this.given[at] ?? this.choose(options.length);
    const taken = wanted < options.length ? wanted : 0;
    const choice = { taken, count: options.length, seen, tried: before?.tried ?? new Map() };
    this.choices.push(choice);
    return choice;
  }

  add(event) {
    const { who, process } = this.context;
    if (process) this.touch(process.cell, false);
    if (event.after !== undefined) this.touch(EVERYTHING, true);
    event = { ...event, context: this.context, label: who ? `${who}: ${event.label}` : event.label };
    const nth = (this.labels.get(event.label) ?? 0) + 1;
    this.labels.set(event.label, nth);
    const id = ++this.created;
    this.pending.push({ id, seq: id, start: this.clock.now, nth, ...event });
    return id;
  }

  remove(id) {
    this.touch(this.pending.find((e) => e.id === id)?.after === undefined ? `event ${id}` : EVERYTHING, true);
    this.pending = this.pending.filter((e) => e.id !== id);
  }

  fire(event) {
    this.touched = new Map();
    this.cells = new Map();
    this.remove(event.id);
    if (event.kind === "quiet") this.touch(EVERYTHING, true);
    this.story.push({ event });
    this.fired++;
    this.last = event;
    this.context = event.context;
    if (event.every) this.pending.push({ ...event, start: this.clock.now, seq: ++this.created });
    this.guard(event.run);
  }

  guard(run) {
    try {
      run();
    } catch (error) {
      this.end(`nothing catches "${message(error)}"`);
    }
  }

  // Runs what can happen next.
  next() {
    if (process.getActiveResourcesInfo().length > quiet) {
      return this.end("waits for something outside the program, which can't be put in every order. Replace it with steps made by `anyTime`");
    }
    const possible = [];
    for (const quiet of [false, true]) {
      if (possible.length > 0) break;
      for (const event of this.pending) {
        const attempt = (event.kind === "quiet") === quiet && this.clock.attempt(event, this.pending, this.last);
        if (attempt) possible.push({ event, attempt });
      }
    }
    if (possible.length === 0) return this.end("never ends, as nothing is left that could wake it up (something real, such as a file, doesn't count)");
    if (this.fired === MAX_STEPS) return this.end(`still going after ${MAX_STEPS} steps`);
    const awake = possible.filter((p) => !this.asleep.has(p.event.id));
    if (awake.length === 0) return this.end(TRIED);
    const { taken, tried } = this.pick(awake.map((p) => `${p.event.id} ${p.event.label}`));
    if (this.skip) for (const { event } of awake.slice(0, taken)) this.asleep.set(event.id, tried.get(event.id));
    this.clock.accept(awake[taken].attempt);
    this.fire(awake[taken].event);
    this.tried = tried;
  }

  // Everything that follows from the last step has happened.
  rest() {
    settle();
    const { touched } = this;
    this.touched = new Map();
    for (const { name, condition } of this.conditions) this.guard(() => condition() || this.end(`"${name}" doesn't hold`));
    // What the conditions see has to come in every order.
    const seen = new Map([...this.watched, ...this.touched]);
    if (this.conditions.length > 0 && clash(seen, touched)) touched.set("conditions", true);
    this.watched = this.touched;
    this.tried?.set(this.last.id, touched);
    for (const [id, other] of this.asleep) if (clash(other, touched)) this.asleep.delete(id);
  }

  all() {
    this.rest();
    while (this.outcome === undefined) {
      this.next();
      if (this.outcome !== TRIED) this.rest();
    }
    if (this.expected && this.choices.length < this.given.length) this.outcome = UNREPEATABLE;
    // `Aff` throws what a fiber failed with in a timer of its own.
    for (let event; this.outcome === "" && this.fired < MAX_STEPS && (event = this.pending.find((e) => e.kind === "timer" && e.after === 0 && !e.every)); ) {
      this.fire(event);
      settle();
    }
    return this;
  }

  shown() {
    if (this.outcome === UNREPEATABLE || this.fired === MAX_STEPS) return this.outcome;
    const lines = this.story.map(({ event, text }) => {
      if (text !== undefined) return { text };
      const twice = this.labels.get(event.label) > 1;
      return { step: event.label + (twice ? ` (number ${event.nth})` : "") };
    });
    return `${this.outcome}${lines.length > 0 ? ` in this order:\n${numbered(lines)}` : ", before anything has happened"}`;
  }
}

const UNREPEATABLE =
  "does something else when it runs again in the same order, so its orders can't be tried. It may keep something from the run before, such as a `Ref` outside the check";

const TRIED = "goes on like another order";

let current = new Run([]);
// The cell of each `Ref`.
const refs = new WeakMap();
// How many handles Node has open when nothing is going on.
let quiet = 0;

const timer = (kind, run, after, args, every) => {
  // Node takes what doesn't fit for 1.
  const time = after > 2 ** 31 - 1 ? 1 : Math.max(0, Math.trunc(after) || 0);
  return current.add({ kind, label: `the ${every ? "interval" : "delay"} of ${time} ms is over`, after: time, every, run: () => run(...args) });
};
globalThis.setTimeout = (run, after, ...args) => timer("timer", run, after, args, false);
globalThis.setInterval = (run, after, ...args) => timer("timer", run, after, args, true);
globalThis.setImmediate = (run, ...args) => timer("immediate", run, 0, args, false);
globalThis.clearTimeout = globalThis.clearInterval = globalThis.clearImmediate = (id) => current.remove(id);

// Node can't go on after an error in one of these.
const { nextTick } = process;
process.nextTick = (run, ...args) => nextTick(() => current.guard(() => run(...args)));

function FakeDate(...args) {
  if (!new.target) return new RealDate(FakeDate.now()).toString();
  return Reflect.construct(RealDate, args.length === 0 ? [FakeDate.now()] : args, new.target);
}
FakeDate.prototype = RealDate.prototype;
Object.setPrototypeOf(FakeDate, RealDate);
FakeDate.now = () => {
  current.touch(EVERYTHING, true);
  return START_OF_TIME + current.clock.read();
};
globalThis.Date = FakeDate;
performance.now = () => Date.now() - START_OF_TIME;
// The same numbers in each run.
Math.random = () => {
  current.touch(EVERYTHING, true);
  current.random = (current.random * 48271) % 2147483647;
  return current.random / 2147483647;
};
for (const name of ["log", "info", "warn", "error", "debug"]) {
  console[name] = (...args) => current.story.push({ text: `logs ${JSON.stringify(format(...args))}` });
}
for (const name of ["uncaughtException", "unhandledRejection"]) process.on(name, (error) => current.end(`nothing catches "${message(error)}"`));

globalThis[Symbol.for("purs-prove.explorer")] = {
  anyTime(name, done) {
    const run = current;
    const id = run.add({ kind: "step", label: name, run: done });
    return () => run.remove(id);
  },
  cell: (place) => current.cell(place),
  touch: (cell, writes) => current.touch(cell, writes),
  // These take what is, or may be, a `Ref`, and give it back.
  made(ref, place) {
    refs.set(ref, current.cell(place));
    return ref;
  },
  read(ref) {
    const cell = refs.get(ref);
    if (cell !== undefined) current.touch(cell, false);
    return ref;
  },
  write(ref) {
    current.touch(refs.get(ref) ?? EVERYTHING, true);
    return ref;
  },
  untilQuiet(done) {
    const run = current;
    const id = run.add({ kind: "quiet", label: "nothing else happens", run: done });
    return () => run.remove(id);
  },
  context: () => current.context,
  within(context, run) {
    const before = current.context;
    current.context = context;
    try {
      run();
    } finally {
      current.context = before;
    }
  },
  crash(process) {
    current.touch(process.cell, true);
    for (const e of current.pending) if (e.context.process === process) current.remove(e.id);
    for (const run of process.crashed.splice(0)) run();
  },
  choose(name, shown) {
    if (shown.length === 0) {
      const error = `"${name}" has nothing to choose from`;
      current.end(error);
      throw new Error(error);
    }
    const labels = shown.map((s) => `${name}: ${s}`);
    current.touch(EVERYTHING, true);
    const { taken } = current.pick(labels);
    current.story.push({ event: { label: labels[taken] } });
    return taken;
  },
  always(name, condition) {
    current.touch(EVERYTHING, true);
    current.conditions.push({ name, condition });
  },
};

const runOnce = (test, given, { expected, skip, choose } = {}) => {
  const run = (current = new Run(given, expected, skip, choose));
  const failed = (error) => () => run.end(`fails with "${message(error)}"`);
  const finished = (ok) => () => run.end(ok ? "" : "false");
  run.guard(test(failed)(finished));
  return run.all();
};

// Runs it in random orders. Returns the first run that goes wrong, with as few detours as
// it can.
const sample = (test, samples, random) => {
  // The choices that weren't the first one.
  const listed = (run) => ({ run, list: run.choices.flatMap(({ taken }, at) => (taken > 0 ? [{ at, taken }] : [])) });
  for (let i = 0; i < samples; i++) {
    const found = runOnce(test, [], { choose: random });
    if (found.outcome === "") continue;
    const best = shorten(listed(found), (detours) => {
      const given = [];
      for (const { at, taken } of detours) given[at] = taken;
      const run = runOnce(test, given);
      return run.outcome === found.outcome ? listed(run) : undefined;
    });
    return best.run;
  }
};

// Orders with the fewest detours come first, so that a failure is easy to follow.
//
// Unless `skip` is set, orders that make no difference are tried too. It needs all that
// steps share to be watched (see watch.js).
//
// `test` takes what to do when it fails and when it ends with a Boolean, and returns
// the effect that starts it.
const search = (test, { limit, skip = false, samples = 0, seed = 1 }) => {
  quiet = process.getActiveResourcesInfo().length;
  const failed = (text) => ({ verdict: "failed", text });
  let runs = 0;
  let orders = 0;
  let todo = [{ given: [], expected: [] }];
  let head = 0;
  while (head < todo.length) {
    const { given, expected } = todo[head];
    todo[head++] = undefined;
    if (head >= 1024 && head * 2 >= todo.length) {
      todo = todo.slice(head);
      head = 0;
    }
    if (runs >= limit) {
      const amount = count(orders, "order");
      if (samples === 0) return failed(`not finished: it holds in the first ${amount}, but there are more. Make it smaller, raise \`--orders\`, or try some of the others with \`--samples\``);
      const found = sample(test, samples, generator(seed));
      return found ? failed(found.shown()) : { verdict: "sampled", text: `${amount} and ${count(samples, "random run")}` };
    }
    const { choices, outcome } = runOnce(test, given, { expected, skip });
    runs++;
    if (outcome !== TRIED) orders++;
    if (outcome !== "" && outcome !== TRIED) return failed(current.shown());
    const taken = choices.map((c) => c.taken);
    for (let i = given.length; i < choices.length; i++) {
      for (let other = 1; other < choices[i].count; other++) todo.push({ given: [...taken.slice(0, i), other], expected: choices });
    }
  }
  return { verdict: "checked", text: count(orders, "order") };
};

export const explore = (test, options) =>
  new Promise((resolve, reject) => {
    realSetImmediate(() => {
      try {
        resolve(search(test, options));
      } catch (error) {
        reject(error);
      }
    });
  });
