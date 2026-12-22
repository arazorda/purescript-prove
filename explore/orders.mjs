// Runs a program once for every order its steps can happen in. Each run starts from
// the beginning and is told which choices to make; after those it takes the first one
// each time, and notes what else it could have done.
//
// Loading this replaces timers, the clock and random numbers, so it has to come before
// the code to check.
import { format } from "node:util";
import { Clock } from "./clock.mjs";
import { count, generator, message, numbered, shorten } from "./common.mjs";

const MAX_STEPS = 1000;
const START_OF_TIME = Date.UTC(2000, 0, 1);

const { setImmediate: realSetImmediate, Date: RealDate } = globalThis;

// Lets promises settle between two steps, and has Node report those that nobody handles.
// Going through the event loop does that too, but takes most of the time. This does nothing
// while a promise is being settled, so the search has to start from outside of one.
const settle = () => process._tickCallback();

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

  // `given` are the choices to make, and `expected` those there were the last time.
  // `choose` picks one of so many when it isn't told what to take.
  constructor(given, expected, choose = () => 0) {
    this.given = given;
    this.expected = expected;
    this.choose = choose;
  }

  end(outcome) {
    this.outcome = this.outcome || outcome;
  }

  // Takes one of these. `options` are what they are called.
  pick(options) {
    if (options.length === 1) return 0;
    const at = this.choices.length;
    const seen = options.join("\n");
    if (at < this.given.length && this.expected && this.expected[at].seen !== seen) this.end(UNREPEATABLE);
    const wanted = this.given[at] ?? this.choose(options.length);
    const taken = wanted < options.length ? wanted : 0;
    this.choices.push({ taken, count: options.length, seen });
    return taken;
  }

  add(event) {
    const { who } = this.context;
    event = { ...event, context: this.context, label: who ? `${who}: ${event.label}` : event.label };
    const nth = (this.labels.get(event.label) ?? 0) + 1;
    this.labels.set(event.label, nth);
    this.pending.push({ id: ++this.created, start: this.clock.now, nth, ...event });
    return this.created;
  }

  remove(id) {
    this.pending = this.pending.filter((e) => e.id !== id);
  }

  fire(event) {
    this.remove(event.id);
    this.story.push({ event });
    this.fired++;
    this.last = event;
    this.context = event.context;
    if (event.every) this.pending.push({ ...event, start: this.clock.now });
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
    const { event, attempt } = possible[this.pick(possible.map((p) => `${p.event.id} ${p.event.label}`))];
    this.clock.accept(attempt);
    this.fire(event);
  }

  all() {
    while (true) {
      settle();
      for (const { name, condition } of this.conditions) this.guard(() => condition() || this.end(`"${name}" doesn't hold`));
      if (this.outcome !== undefined) break;
      this.next();
    }
    if (this.expected && this.choices.length < this.given.length) this.outcome = UNREPEATABLE;
    // `Aff` throws what a fiber failed with in a timer of its own.
    for (let event; this.outcome === "" && this.fired < MAX_STEPS && (event = this.pending.find((e) => e.after === 0)); ) {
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

let current = new Run([]);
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

globalThis.Date = class extends RealDate {
  constructor(...args) {
    super(...(args.length === 0 ? [Date.now()] : args));
  }
  static now() {
    return START_OF_TIME + current.clock.read();
  }
};
performance.now = () => Date.now() - START_OF_TIME;
// The same numbers in each run.
Math.random = () => {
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
  untilQuiet(done) {
    current.add({ kind: "quiet", label: "nothing else happens", run: done });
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
    current.pending = current.pending.filter((e) => e.context.process !== process);
    for (const run of process.crashed.splice(0)) run();
  },
  choose(name, shown) {
    const labels = shown.map((s) => `${name}: ${s}`);
    const taken = current.pick(labels);
    current.story.push({ event: { label: labels[taken] } });
    return taken;
  },
  always(name, condition) {
    current.conditions.push({ name, condition });
  },
};

const runOnce = (test, given, expected, choose) => {
  const run = (current = new Run(given, expected, choose));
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
    const found = runOnce(test, [], null, random);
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
// `test` takes what to do when it fails and when it ends with a Boolean, and returns
// the effect that starts it.
const search = (test, { limit, samples = 0, seed = 1 }) => {
  quiet = process.getActiveResourcesInfo().length;
  const failed = (text) => ({ verdict: "failed", text });
  let orders = 0;
  const todo = [{ given: [], expected: [] }];
  for (const { given, expected } of todo) {
    if (orders === limit) {
      const amount = count(orders, "order");
      if (samples === 0) return failed(`not finished: it holds in the first ${amount}, but there are more. Make it smaller, raise \`--orders\`, or try some of the others with \`--samples\``);
      const found = sample(test, samples, generator(seed));
      return found ? failed(found.shown()) : { verdict: "sampled", text: `${amount} and ${count(samples, "random run")}` };
    }
    const { choices, outcome } = runOnce(test, given, expected);
    orders++;
    if (outcome !== "") return failed(current.shown());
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
