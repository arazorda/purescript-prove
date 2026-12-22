// Runs a program once for every order its steps can happen in. Each run starts from
// the beginning and is told which choices to make; after those it takes the first one
// each time, and notes what else it could have done.
//
// Loading this replaces timers, the clock and random numbers, so it has to come before
// the code to check.
import { format } from "node:util";
import { promiseHooks } from "node:v8";
import { Clock } from "./clock.mjs";
import { message } from "./message.mjs";
import { generator, shorten } from "./random.mjs";

const MAX_STEPS = 1000;
const START_OF_TIME = Date.UTC(2000, 0, 1);

const { setImmediate: realSetImmediate, setTimeout: realSetTimeout } = globalThis;
const RealDate = Date;

// Promises settle between two steps, and Node reports those that nobody handles. That
// takes a turn of its event loop, which is slow, so it only starts once the program
// has made one.
let running = false;
let usesPromises = false;
const noticed = () => {
  if (running) usesPromises = true;
};
promiseHooks.onInit(noticed);
for (const [home, name] of [[process, "nextTick"], [globalThis, "queueMicrotask"]]) {
  const real = home[name];
  home[name] = (...args) => {
    noticed();
    real.apply(home, args);
  };
}
const settled = () => new Promise((resolve) => realSetImmediate(resolve));

class Run {
  clock = new Clock();
  pending = [];
  created = 0;
  labels = new Map();
  choices = [];
  steps = [];
  conditions = [];
  outcome = null;
  random = 1;
  fired = 0;
  idle = false;

  // `expected` is what it could choose from the last time. `choose` picks one of so many
  // when it isn't told what to take.
  constructor(given, expected, choose = () => 0) {
    this.given = given;
    this.expected = expected;
    this.choose = choose;
  }

  end(outcome) {
    this.outcome ??= outcome;
  }

  // Takes one of these. `options` are what they are called.
  pick(options) {
    if (options.length === 1) return 0;
    const at = this.choices.length;
    const seen = options.join("\n");
    if (this.expected && at < this.given.length && this.expected[at].seen !== seen) {
      this.end({ kind: "unrepeatable" });
      return 0;
    }
    const wanted = this.given[at] ?? this.choose(options.length);
    const taken = wanted < options.length ? wanted : 0;
    this.choices.push({ taken, count: options.length, seen });
    return taken;
  }

  add(event) {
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
    this.steps.push({ event });
    this.fired++;
    this.last = event;
    if (event.every) this.pending.push({ ...event, start: this.clock.now });
    this.guard(event.run);
  }

  guard(run) {
    running = true;
    try {
      run();
    } catch (error) {
      this.end({ kind: "uncaught", message: message(error) });
    }
    running = false;
  }

  check() {
    for (const { name, condition } of this.conditions) {
      if (this.outcome) return;
      this.guard(() => condition() || this.end({ kind: "condition", name }));
    }
  }

  // Runs what can happen next, or ends if nothing can.
  next() {
    // Something real is under way, such as a file or a connection.
    if (process.getActiveResourcesInfo().length > quiet) return this.end({ kind: "outside" });
    const possible = [];
    for (const event of this.pending) {
      const attempt = this.clock.attempt(event, this.pending, this.last);
      if (attempt) possible.push({ event, attempt });
    }
    if (possible.length === 0) {
      this.idle = true;
      return;
    }
    if (this.fired >= MAX_STEPS) return this.end({ kind: "endless", steps: MAX_STEPS });
    const { event, attempt } = possible[this.pick(possible.map((p) => `${p.event.id} ${p.event.label}`))];
    if (this.outcome) return;
    this.clock.accept(attempt);
    this.fire(event);
  }

  // Nothing can happen, unless it waits for something real, such as a file.
  async waitForReal() {
    const before = this.created;
    await new Promise((resolve) => realSetTimeout(resolve, 100));
    const awake = this.outcome || this.created > before;
    this.outcome = { kind: awake ? "outside" : "stuck" };
  }

  // `Aff` throws what a fiber failed with in a timer of its own.
  async finish() {
    for (let i = 0; i < 100 && this.outcome.kind === "true"; i++) {
      const event = this.pending.find((e) => e.after === 0);
      if (!event) return;
      this.outcome = null;
      this.clock.accept({ times: [...this.clock.times, this.clock.times.at(-1)], added: [] });
      this.fire(event);
      if (usesPromises) await settled();
      this.outcome ??= { kind: "true" };
    }
  }

  story() {
    return this.steps.map(({ event, text }) => {
      if (text !== undefined) return { text };
      const twice = this.labels.get(event.label) > 1;
      return { step: event.label + (twice ? ` (${ordinal(event.nth)} started)` : "") };
    });
  }
}

const ordinal = (n) => n + (n % 100 >= 11 && n % 100 <= 13 ? "th" : ["th", "st", "nd", "rd"][n % 10] ?? "th");

let current = new Run([], []);
// How many handles Node has open when nothing is going on.
let quiet = 0;

const timer = (kind, run, after, args, every) => {
  // Node takes what doesn't fit for 1.
  const time = after > 2 ** 31 - 1 ? 1 : Math.max(0, Math.trunc(after) || 0);
  const label = `the ${every ? "interval" : "delay"} of ${time} ms is over`;
  return current.add({ kind, label, after: time, every, run: () => run(...args) });
};
const clear = (id) => current.remove(id);
globalThis.setTimeout = (run, after, ...args) => timer("timer", run, after, args, false);
globalThis.setInterval = (run, after, ...args) => timer("timer", run, after, args, true);
globalThis.setImmediate = (run, ...args) => timer("immediate", run, 0, args, false);
globalThis.clearTimeout = globalThis.clearInterval = globalThis.clearImmediate = clear;

let readsClock = false;
const now = () => {
  readsClock = true;
  return START_OF_TIME + current.clock.read();
};
globalThis.Date = class extends RealDate {
  constructor(...args) {
    if (args.length === 0) super(now());
    else super(...args);
  }
  static now() {
    return now();
  }
};
performance.now = () => now() - START_OF_TIME;
// The same numbers in each run.
Math.random = () => {
  current.random = (current.random * 48271) % 2147483647;
  return current.random / 2147483647;
};
for (const name of ["log", "info", "warn", "error", "debug"]) {
  console[name] = (...args) => current.steps.push({ text: format(...args) });
}
const uncaught = (error) => current.end({ kind: "uncaught", message: message(error) });
process.on("uncaughtException", uncaught);
process.on("unhandledRejection", uncaught);

globalThis[Symbol.for("purs-prove.explorer")] = {
  anyTime(name, done) {
    const run = current;
    const id = run.add({ kind: "step", label: `${name}: done`, run: done });
    return () => run.remove(id);
  },
  choose(name, shown) {
    if (shown.length === 0) throw new Error(`There is nothing to choose from for ${name}`);
    const taken = current.pick(shown.map((s) => `${name}: ${s}`));
    current.steps.push({ event: { label: `${name}: ${shown[taken]}` } });
    return taken;
  },
  always(name, condition) {
    current.conditions.push({ name, condition });
  },
};

const runOnce = async (test, given, expected, choose) => {
  const run = (current = new Run(given, expected, choose));
  const failed = (error) => () => run.end({ kind: "failed", message: message(error) });
  const finished = (ok) => () => run.end({ kind: ok ? "true" : "false" });
  run.guard(test(failed)(finished));
  while (true) {
    if (usesPromises) await settled();
    run.check();
    if (run.outcome) break;
    run.next();
    if (run.idle) await run.waitForReal();
  }
  if (expected && run.choices.length < given.length) run.outcome = { kind: "unrepeatable" };
  await run.finish();
  return run;
};

// Runs it in random orders. Returns the first run that goes wrong, with as few detours as
// it can.
const sample = async (test, samples, random, busy) => {
  for (let i = 0; i < samples; i++) {
    busy();
    const found = await runOnce(test, [], null, random);
    if (found.outcome.kind === "true") continue;
    // Which choices weren't the first one.
    const listed = (run) => ({ run, list: run.choices.flatMap(({ taken }, at) => (taken > 0 ? [{ at, taken }] : [])) });
    const best = await shorten(listed(found), async (detours) => {
      busy();
      const given = [];
      for (const { at, taken } of detours) given[at] = taken;
      const run = await runOnce(test, Array.from(given, (taken) => taken ?? 0), null);
      return run.outcome.kind === found.outcome.kind && run.outcome.name === found.outcome.name ? listed(run) : null;
    });
    return best.run;
  }
};

// Orders with the fewest detours come first, so that a failure is easy to follow.
//
// `test` takes what to do when it fails and when it ends with a Boolean, and returns
// the effect that starts it.
export const explore = async (test, { limit, samples = 0, seed = 1 }, onBusy = () => {}) => {
  await settled();
  quiet = process.getActiveResourcesInfo().length;
  let orders = 0;
  let level = [{ choices: [], at: 0, take: 0 }];
  let told = RealDate.now();
  const busy = () => {
    if (RealDate.now() - told < 1000) return;
    told = RealDate.now();
    onBusy();
  };
  const wrong = (run) => ({ ...run.outcome, orders, readsClock, story: run.story() });
  while (level.length > 0) {
    const following = [];
    for (const { choices, at, take } of level) {
      if (orders >= limit) {
        if (samples === 0) return { kind: "unfinished", orders, readsClock };
        const found = await sample(test, samples, generator(seed), busy);
        return found ? wrong(found) : { kind: "sampled", orders, runs: samples, readsClock };
      }
      const given = choices.slice(0, at).map((c) => c.taken);
      if (choices.length > 0) given.push(take);
      const run = await runOnce(test, given, choices);
      orders++;
      if (run.outcome.kind !== "true") return wrong(run);
      for (let i = given.length; i < run.choices.length; i++) {
        for (let other = 1; other < run.choices[i].count; other++) {
          following.push({ choices: run.choices, at: i, take: other });
        }
      }
      busy();
    }
    level = following;
  }
  return { kind: "true", orders, readsClock };
};
