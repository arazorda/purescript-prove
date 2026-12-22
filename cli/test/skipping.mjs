// Runs random programs on the real `Aff` in every order, with and without leaving out those
// that make no difference. Both have to end in the same ways.
import assert from "node:assert/strict";
import { test } from "node:test";
import { generator } from "../../explore/common.mjs";
import { explore } from "../../explore/orders.mjs";
import { unwatched } from "../../explore/watch.mjs";

const load = (module) => import(`../../output/${module}/index.js`);
const Aff = await load("Effect.Aff");
const AVar = await load("Effect.Aff.AVar");
const Ref = await load("Effect.Ref");
const { Right } = await load("Data.Either");
const { unit } = await load("Data.Unit");
const explorer = globalThis[Symbol.for("purs-prove.explorer")];

const below = generator(Number(process.env.SEED ?? 1));
const oneOf = (list) => list[below(list.length)];

// Programs are written down first, so that they are the same in each run.
const body = (depth) => Array.from({ length: 1 + below(2) }, () => (below(4) > 0 ? [{ kind: "step" }, action(depth)] : [action(depth)])).flat();
const action = (depth) => {
  const kinds = ["change", "change", "set", "see", "watch", "now", "random", "choose", "quiet", "delay", "put", "take", "tryTake", "peek", "join", "kill", "delay", "crash"];
  const kind = oneOf(depth > 0 ? [...kinds, "both", "either", "guarded", "ask", "fork", "suspend", "supervise"] : kinds);
  const at = below(2);
  if (["both", "either"].includes(kind)) return { kind, at, a: body(depth - 1), b: body(depth - 1) };
  return ["guarded", "ask", "fork", "suspend", "supervise"].includes(kind) ? { kind, at, a: body(depth - 1) } : { kind, at };
};

const bind = Aff.bindAff.bind;
const then = (a, b) => bind(a)(() => b);
const effect = Aff.monadEffectAff.liftEffect;
const { parallel, sequential } = Aff.parallelAff;
const step = Aff.makeAff((done) => () => {
  const cancel = explorer.anyTime("step", done(Right.create(unit)));
  return Aff.effectCanceler(cancel);
});
const quiet = Aff.makeAff((done) => () => {
  explorer.untilQuiet(done(Right.create(unit)));
  return Aff.nonCanceler;
});

const program = ({ fibers, waits }, note) => {
  const world = effect(() => {
    const refs = [1, 2].map((n) => Ref.new(n)());
    return { refs, watched: [], fibers: Ref.new([])(), process: { crashed: [], cell: explorer.cell() } };
  });
  return bind(world)((w) => bind(AVar.new(7))((full) => bind(AVar.empty)((free) => {
    const vars = [full, free];
    // Each fiber keeps what it has seen for itself.
    const run = (actions, own) => actions.reduceRight((rest, a) => then(one(a, own), rest), Aff.applicativeAff.pure(unit));
    const say = (own, what) => effect(Ref.modify_((s) => `${s}${what} `)(own));
    const fork = (actions, name, how = Aff.forkAff) => bind(effect(Ref.new(`${name}: `)))((own) =>
      bind(how(Aff.attempt(run(actions, own))))((fiber) => effect(Ref.modify_((all) => [...all, { fiber, own }])(w.fibers))));
    const withFiber = (at, use) => bind(effect(Ref.read(w.fibers)))((all) => (all[at] ? use(all[at].fiber) : Aff.applicativeAff.pure(unit)));
    const one = ({ kind, at, a, b }, own) => {
      switch (kind) {
        case "step": return step;
        case "change": return effect(Ref.modify_((n) => (n * 3 + at + 1) % 1000)(w.refs[at]));
        case "set": return effect(Ref.write(at + 5)(w.refs[at]));
        // The values one after another, however long each of them stays.
        case "watch": return effect(() => {
          const seen = [];
          w.watched.push(seen);
          explorer.always("anything", () => {
            const value = w.refs.map((r) => Ref.read(r)()).join("-");
            if (seen.at(-1) !== value) seen.push(value);
            return true;
          });
        });
        case "now": return bind(effect(() => Date.now()))((n) => say(own, `at ${n % 1000}`));
        case "random": return bind(effect(() => Math.random()))((n) => say(own, String(n).slice(2, 6)));
        case "choose": return bind(effect(() => explorer.choose("which", ["a", "b"])))((n) => say(own, `chose ${n}`));
        case "quiet": return quiet;
        case "see": return bind(effect(Ref.read(w.refs[at])))((n) => say(own, n));
        case "put": return AVar.put(at)(vars[at]);
        case "take": return bind(AVar.take(vars[at]))((n) => say(own, `took ${n}`));
        case "tryTake": return bind(AVar.tryTake(vars[at]))((m) => say(own, m.value0 ?? "nothing"));
        case "peek": return bind(AVar.read(vars[at]))((n) => say(own, `read ${n}`));
        case "join": return withFiber(at, (f) => then(Aff.joinFiber(f), say(own, "joined")));
        case "kill": return withFiber(at, (f) => then(Aff.killFiber(new Error("killed"))(f), say(own, "killed")));
        case "delay": return Aff.delay(10 * (at + 1));
        case "crash": return effect(() => explorer.crash(w.process));
        case "both": return sequential(Aff.applyParAff.apply(Aff.functorParAff.map(() => () => unit)(parallel(run(a, own))))(parallel(run(b, own))));
        case "either": return sequential(Aff.altParAff.alt(parallel(run(a, own)))(parallel(run(b, own))));
        case "guarded": return Aff.bracket(step)(() => then(step, say(own, "over")))(() => run(a, own));
        case "ask": return effect(() => explorer.within({ who: "", process: w.process }, Aff.launchAff_(run(a, own))));
        case "fork": return fork(a, "inner");
        case "suspend": return fork(a, "later", Aff.suspendAff);
        case "supervise": return Aff.supervise(then(fork(a, "supervised"), step));
      }
    };
    const look = effect(() => note([...w.refs.map((r) => Ref.read(r)()), ...Ref.read(w.fibers)().map(({ own }) => Ref.read(own)()), ...w.watched.map(String).sort()].join("; ")));
    return then(fibers.reduceRight((rest, f, i) => then(fork(f, i), rest), waits ? quiet : then(step, step)), look);
  })));
};

const outcomes = async (described, skip) => {
  const ends = new Set();
  const check = (failed) => (finished) => Aff.runAff_((e) => (e instanceof Right ? finished(true) : failed(e.value0)))(program(described, (end) => ends.add(end)));
  const { verdict, text } = await explore(check, { limit: 2_000, skip });
  return { ends, verdict, text, orders: parseInt(text) };
};

// Which of two equal timers comes first depends on which was started first.
const timers = {
  fibers: [
    [{ kind: "step" }, { kind: "change", at: 1 }, { kind: "delay", at: 0 }, { kind: "change", at: 0 }],
    [{ kind: "step" }, { kind: "delay", at: 0 }, { kind: "see", at: 1 }, { kind: "set", at: 0 }],
  ],
  waits: true,
};

test("leaving out orders that make no difference changes no outcome", async () => {
  assert.deepEqual(unwatched, []);
  let [all, some, compared] = [0, 0, 0];
  for (let i = 0; i < Number(process.env.RUNS ?? 400); i++) {
    const described = i === 0 ? timers : { fibers: Array.from({ length: 2 + below(2) }, () => body(1)), waits: below(3) > 0 };
    const full = await outcomes(described, false);
    // Too many to compare.
    if (full.text.startsWith("not finished")) continue;
    const { ends, verdict, text, orders } = await outcomes(described, true);
    const about = JSON.stringify({ described, full: full.text, text });
    assert.equal(verdict, full.verdict, about);
    if (verdict !== "checked") continue;
    assert.deepEqual([...full.ends.difference(ends)], [], about);
    compared++;
    all += full.orders;
    some += orders;
  }
  if (process.env.RUNS) process.stdout.write(`${JSON.stringify({ compared, all, some })}\n`);
  assert(compared > 200 && some < all / 2, `compared ${compared}, ${some} of ${all}`);
});
