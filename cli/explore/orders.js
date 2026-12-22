// Runs a program once for every order its steps can happen in. Each run starts from
// the beginning and is told which choices to make; after those it takes the first one
// each time, and records which steps clash so only conflicting orders are backtracked.
//
// Two steps that touch nothing of the same make no difference the other way around.
// Using Source-DPOR (Abdulla et al., 2014) with sleep sets (Godefroid, 1996), we only
// backtrack at choice points where a later step races with (or is disabled by) the
// chosen step, and keep already-explored steps asleep in sibling branches until
// something clashes with them.
//
// Loading this replaces timers, the clock and random numbers, so it has to come before
// the code to check.
import { format } from "node:util";
import { Clock } from "./clock.js";
import { count, generator, message, numbered, shorten } from "./common.js";

const MAX_STEPS = 1000;
const MAX_MINIMIZE_RUNS = 100;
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

// Whether the process has crashed since. What was going on in it never goes on then.
const isGone = ({ process, epoch }) => process !== undefined && process.epoch !== epoch;

class Run {
  clock = new Clock();
  pending = [];
  created = 0;
  // How many events have each label.
  labels = new Map();
  choices = [];
  // Unskipped choice indices for replaying/minimizing a failing run without sleep sets.
  replay = [];
  // Executed steps, used for happens-before and race detection in Source-DPOR.
  trace = [];
  stepIndex = -1;
  finalPossibleIds = null;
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

  // `stack` is the DFS prefix of choice frames from `search`; `given` is a flat array
  // of choice indices used by `minimize` / `sample`.
  constructor({ given, stack, skip = false, choose = () => 0 } = {}) {
    this.given = given;
    this.stack = stack;
    this.skip = skip;
    this.choose = choose;
  }

  end(outcome) {
    if (outcome !== TRIED && outcome !== UNREPEATABLE) this.touch(EVERYTHING, true);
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

  // Takes one of the `choose` options. All options are always explored.
  pickChoose(options) {
    if (options.length === 1) return 0;
    const at = this.choices.length;
    const seen = options.join("\n");
    const before = this.stack && at < this.stack.length ? this.stack[at] : undefined;
    if (before) {
      if (before.kind !== "choose" || before.seen !== seen) this.end(UNREPEATABLE);
      this.choices.push(before);
      const taken = before.taken < options.length ? before.taken : 0;
      this.replay.push(taken);
      return taken;
    }
    const wanted = this.given?.[at] ?? this.choose(options.length);
    const taken = wanted < options.length ? wanted : 0;
    this.choices.push({ kind: "choose", seen, count: options.length, taken, next: 1 });
    this.replay.push(taken);
    return taken;
  }

  // Takes one of the awake steps.
  pickStep(awake, awakeIds) {
    if (awake.length === 1) return { taken: 0, sleepIds: null, tried: null };
    const at = this.choices.length;
    const seen = awake.map((p) => `${p.event.id} ${p.event.label}`).join("\n");
    const before = this.stack && at < this.stack.length ? this.stack[at] : undefined;
    if (before) {
      if (before.kind !== "step" || before.seen !== seen) this.end(UNREPEATABLE);
      this.choices.push(before);
      return before.taken < awake.length ? before : { ...before, taken: 0 };
    }
    const wanted = this.given?.[at] ?? this.choose(awake.length);
    const taken = wanted < awake.length ? wanted : 0;
    const chosenId = awakeIds[taken];
    const frame = {
      kind: "step",
      seen,
      eventIds: awakeIds,
      awakeSet: new Set(awakeIds),
      taken,
      done: new Set([chosenId]),
      backtrack: this.skip ? new Set([chosenId]) : new Set(awakeIds),
      sleepIds: [],
      tried: new Map(),
    };
    this.choices.push(frame);
    return frame;
  }

  add(event) {
    const { who, process } = this.context;
    if (process) this.touch(process.cell, false);
    if (event.after !== undefined) this.touch(EVERYTHING, true);
    event = { ...event, context: this.context, label: who ? `${who}: ${event.label}` : event.label };
    const nth = (this.labels.get(event.label) ?? 0) + 1;
    this.labels.set(event.label, nth);
    const id = ++this.created;
    if (isGone(this.context)) return id;
    this.pending.push({ id, seq: id, start: this.clock.now, nth, createdBy: this.stepIndex, ...event });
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
    if (event.context.process) this.touch(event.context.process.cell, false);
    if (event.kind === "quiet") this.touch(EVERYTHING, true);
    this.story.push({ event });
    this.fired++;
    this.last = event;
    this.context = event.context;
    if (event.every) this.pending.push({ ...event, start: this.clock.now, seq: ++this.created, createdBy: this.stepIndex });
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
    for (const isQuiet of [false, true]) {
      if (possible.length > 0) break;
      for (const event of this.pending) {
        const attempt = (event.kind === "quiet") === isQuiet && this.clock.attempt(event, this.pending, this.last);
        if (attempt) possible.push({ event, attempt });
      }
    }
    if (possible.length === 0) return this.end("never ends, as nothing is left that could wake it up (something real, such as a file, doesn't count)");
    if (this.fired === MAX_STEPS) return this.end(`still going after ${MAX_STEPS} steps`);
    const possibleIds = new Set(possible.map((p) => p.event.id));
    const awake = possible.filter((p) => !this.asleep.has(p.event.id));
    if (awake.length === 0) {
      this.finalPossibleIds = possibleIds;
      return this.end(TRIED);
    }
    const awakeIds = awake.map((p) => p.event.id);
    const asleepIds = this.skip ? new Set(this.asleep.keys()) : null;
    const choiceIndex = awake.length > 1 ? this.choices.length : -1;
    const frame = this.pickStep(awake, awakeIds);
    const chosen = awake[frame.taken];
    if (possible.length > 1) this.replay.push(possible.indexOf(chosen));
    if (this.skip && frame.sleepIds) {
      for (const id of frame.sleepIds) {
        const touched = frame.tried.get(id);
        if (touched) this.asleep.set(id, touched);
      }
    }
    this.clock.accept(chosen.attempt);
    this.stepIndex = this.trace.length;
    this.trace.push({
      eventId: chosen.event.id,
      kind: chosen.event.kind,
      createdBy: chosen.event.createdBy,
      possibleIds,
      awakeIds,
      asleepIds,
      choiceIndex,
      touched: null,
    });
    this.fire(chosen.event);
    this.tried = frame.tried;
  }

  // Everything that follows from the last step has happened.
  rest() {
    settle();
    const { touched } = this;
    this.touched = new Map();
    for (const { name, condition } of this.conditions) this.guard(() => condition() || this.end(`"${name}" doesn't hold`));
    // What the conditions see has to come in every order.
    const seen = new Map([...this.watched, ...this.touched]);
    if (this.conditions.length > 0 && clash(seen, touched)) {
      touched.set("conditions", true);
      for (const cell of this.touched.keys()) if (!touched.has(cell)) touched.set(cell, false);
    }
    this.watched = this.touched;
    if (this.stepIndex >= 0) {
      this.trace[this.stepIndex].touched = touched;
      this.tried?.set(this.last.id, touched);
    }
    for (const [id, other] of this.asleep) if (clash(other, touched)) this.asleep.delete(id);
  }

  all() {
    this.rest();
    while (this.outcome === undefined) {
      this.next();
      if (this.outcome !== TRIED) this.rest();
    }
    if (this.stack && this.choices.length < this.stack.length) this.outcome = UNREPEATABLE;
    this.stepIndex = -1;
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

let current = new Run();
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
  isGone: () => isGone(current.context),
  // Runs it as part of that. Does nothing if its process has crashed since.
  within(context, run) {
    if (context.process) current.touch(context.process.cell, false);
    if (isGone(context)) return;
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
    // Before anything else, as what follows can wake others in the same process.
    process.epoch++;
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
    const taken = current.pickChoose(labels);
    current.story.push({ event: { label: labels[taken] } });
    return taken;
  },
  always(name, condition) {
    current.touch(EVERYTHING, true);
    current.conditions.push({ name, condition });
  },
};

const runOnce = (test, options = {}) => {
  const run = (current = new Run(options));
  const failed = (error) => () => run.end(`fails with "${message(error)}"`);
  const finished = (ok) => () => run.end(ok ? "" : "false");
  run.guard(test(failed)(finished));
  return run.all();
};

// Re-runs a failing trace with detours removed so the reported counterexample is minimal.
const minimize = (test, found, maxRuns = MAX_MINIMIZE_RUNS) => {
  if (found.outcome === UNREPEATABLE || found.fired >= MAX_STEPS) return found;
  const start = found.skip ? runOnce(test, { given: found.replay }) : found;
  if (start.outcome !== found.outcome) return found;
  const listed = (run) => ({ run, list: run.choices.flatMap(({ taken }, at) => (taken > 0 ? [{ at, taken }] : [])) });
  let tries = 0;
  const best = shorten(listed(start), (detours) => {
    if (tries >= maxRuns) return undefined;
    tries++;
    const given = [];
    for (const { at, taken } of detours) given[at] = taken;
    const run = runOnce(test, { given });
    return run.outcome === found.outcome ? listed(run) : undefined;
  });
  return best.run;
};

// Runs it in random orders. Returns the first run that goes wrong, with as few detours as
// it can.
const sample = (test, samples, random) => {
  for (let i = 0; i < samples; i++) {
    const found = runOnce(test, { choose: random });
    if (found.outcome === "") continue;
    return minimize(test, found, Infinity);
  }
};

// Source-DPOR race detection: adds backtrack entries to choice frames where a later step
// races with (or is disabled by) the step that was taken.
const addRaces = (run, stack) => {
  const { trace, outcome, finalPossibleIds } = run;
  const n = trace.length;
  const hb = new Array(n);

  // Disabling races: step i disabled an awake alternative q, or ended before q ran.
  for (let i = 0; i < n; i++) {
    const step = trace[i];
    if (step.choiceIndex === -1) continue;
    const frame = stack[step.choiceIndex];
    const nextPossible = i + 1 < n ? trace[i + 1].possibleIds : outcome === TRIED ? finalPossibleIds : null;
    const disables = (q) => step.possibleIds.has(q) && !nextPossible?.has(q);
    // What is asleep never happens in this run then, so that nothing later can race with it.
    if ([...step.asleepIds].some(disables)) for (const id of step.awakeIds) frame.backtrack.add(id);
    for (const q of step.awakeIds) {
      if (q !== step.eventId && disables(q)) frame.backtrack.add(q);
    }
  }

  // Reversible conflict races.
  for (let j = 0; j < n; j++) {
    const stepJ = trace[j];
    let anc = 0n;
    for (let i = j - 1; i >= 0; i--) {
      const bitI = 1n << BigInt(i);
      if ((anc & bitI) !== 0n) continue;
      const stepI = trace[i];
      const enables = stepJ.createdBy === i || (stepI.kind !== "quiet" && stepJ.kind === "quiet");
      if (enables) {
        anc |= bitI | hb[i];
        continue;
      }
      if (!clash(stepI.touched, stepJ.touched)) continue;
      const ancBeforeI = anc;
      anc |= bitI | hb[i];

      if (stepI.choiceIndex === -1) continue;
      const frame = stack[stepI.choiceIndex];
      let vMask = 0n;
      let satisfied = false;
      let candidate = undefined;
      for (let k = i + 1; k <= j; k++) {
        if (k < j && (hb[k] & bitI) !== 0n) continue;
        const deps = k < j ? hb[k] : ancBeforeI;
        const isInitial = (deps & vMask) === 0n;
        vMask |= 1n << BigInt(k);
        if (!isInitial) continue;
        const id = trace[k].eventId;
        if (frame.backtrack.has(id) || stepI.asleepIds.has(id)) {
          satisfied = true;
          break;
        }
        if (candidate === undefined && frame.awakeSet.has(id)) candidate = id;
      }
      if (!satisfied && candidate !== undefined) frame.backtrack.add(candidate);
    }
    hb[j] = anc;
  }
};

// Moves the DFS stack to the next untried alternative, returning false when done.
const advance = (stack) => {
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    if (top.kind === "choose") {
      if (top.next < top.count) {
        top.taken = top.next++;
        return true;
      }
    } else {
      let nextId = undefined;
      for (const id of top.backtrack) {
        if (!top.done.has(id)) {
          nextId = id;
          break;
        }
      }
      if (nextId !== undefined) {
        top.sleepIds = [...top.done];
        top.done.add(nextId);
        top.taken = top.eventIds.indexOf(nextId);
        return true;
      }
    }
    stack.pop();
  }
  return false;
};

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
  let stack = [];
  while (true) {
    if (runs >= limit) {
      const amount = count(orders, "order");
      if (samples === 0) return failed(`not finished: it holds in the first ${amount}, but there are more. Make it smaller, raise \`--orders\`, or try some of the others with \`--samples\``);
      const found = sample(test, samples, generator(seed));
      return found ? failed(found.shown()) : { verdict: "sampled", text: `${amount} and ${count(samples, "random run")}` };
    }
    const run = runOnce(test, { stack, skip });
    runs++;
    if (run.outcome !== TRIED) orders++;
    if (run.outcome !== "" && run.outcome !== TRIED) return failed(minimize(test, run).shown());
    stack = run.choices;
    if (skip) addRaces(run, stack);
    if (!advance(stack)) break;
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
