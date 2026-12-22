// Compares the search through a machine's states with a much simpler one, on small random
// machines. Whether something happens eventually is decided here by trying every set of
// states a run could stay in forever.
import assert from "node:assert/strict";
import { test } from "node:test";
import { explore } from "../cli/explore/states.mjs";
import { generator } from "../cli/explore/common.mjs";

const random = generator(1);
const some = (n, chance) => Array.from({ length: n }, () => random(100) < chance);
const range = (n) => [...Array(n).keys()];

const RULES = ["always", "eachStep", "stopsOnlyWhen", "canReach", "eventually", "leadsTo", "settles"];

const randomMachine = (kind) => {
  const size = 1 + random(6);
  const actions = 1 + random(4);
  return {
    actions,
    next: range(size).map((s) => range(actions).map(() => (random(100) < 45 ? s : random(size)))),
    start: random(4) === 0 ? [random(size), random(size)] : [random(size)],
    rule: { kind, state: some(size, ["always", "stopsOnlyWhen"].includes(kind) ? 80 : 35), since: some(size, 40), step: range(size).map(() => some(size, 85)) },
    fair: range(random(4)).map(() => ({ strong: random(2) === 0, has: some(actions, 55) })),
    inside: some(size, random(4) === 0 ? 75 : 100),
  };
};

// It can go round between 1 and 2 forever, but only by staying away from 0, where a
// strongly fair action leads out. Random machines are hardly ever like this.
const aroundFairness = {
  actions: 3,
  next: [[0, 3, 1], [2, 1, 0], [1, 2, 2], [3, 3, 3]],
  start: [1],
  rule: { kind: "eventually", state: [false, false, false, true] },
  fair: [{ strong: false, has: [true, false, false] }, { strong: true, has: [false, true, false] }],
  inside: [true, true, true, true],
};

const toCheck = ({ actions, next, start, rule, fair, inside }) => (use) =>
  use({
    // Equal states are different objects, as they are in a program.
    start: start.map((id) => ({ id })),
    actions: range(actions),
    step: (s) => (a) => ({ id: next[s.id][a] }),
    rules: [
      { kind: rule.kind, state: (s) => rule.kind === "eachStep" || rule.state[s.id], since: (s) => rule.since[s.id], step: (a) => () => (b) => rule.step[a.id][b.id] },
      ...fair.map((f) => ({ kind: f.strong ? "stronglyFair" : "fair", action: (a) => f.has[a] })),
      { kind: "onlyWhile", state: (s) => inside[s.id] },
    ],
    showState: (s) => String(s.id),
    showAction: String,
    numbering: () => {
      const known = new Map();
      return (s) => () => known.get(s.id) ?? (known.set(s.id, known.size), known.size - 1);
    },
  });

// The simple version.
const holds = ({ actions, next, start, rule, fair, inside }) => {
  const steps = next.map((targets, s) => (inside[s] ? range(actions).filter((a) => targets[a] !== s).map((a) => ({ a, t: targets[a] })) : []));
  const closure = (from, allowed) => {
    const seen = new Set(from.filter(allowed));
    for (const s of seen) for (const { t } of steps[s]) if (allowed(t)) seen.add(t);
    return [...seen];
  };
  // Can a run stay in exactly these states forever, going through all of them?
  const canStay = (set) => {
    const within = (s) => set.includes(s);
    const inner = set.flatMap((s) => steps[s].filter((e) => within(e.t)));
    if (!set.every((s) => closure([s], within).length === set.length)) return false;
    return fair.every((f) => {
      if (inner.some((e) => f.has[e.a])) return true;
      const possible = set.map((s) => steps[s].some((e) => f.has[e.a]));
      return f.strong ? !possible.includes(true) : possible.includes(false);
    });
  };
  const reached = closure(start, () => true);
  const { kind, state, since, step } = rule;
  if (kind === "always") return reached.every((s) => state[s]);
  if (kind === "canReach") return reached.some((s) => state[s]);
  if (kind === "eachStep") return reached.every((s) => steps[s].every((e) => step[s][e.t]));
  if (kind === "stopsOnlyWhen") return reached.every((s) => !inside[s] || steps[s].length > 0 || state[s]);
  const there = closure(kind === "leadsTo" ? reached.filter((s) => since[s]) : start, (s) => inside[s] && (kind === "settles" || !state[s]));
  return range(2 ** there.length).slice(1).every((bits) => {
    const set = there.filter((_, i) => bits & (1 << i));
    return set.every((s) => state[s]) || !canStay(set);
  });
};

for (const kind of RULES) {
  test(`${kind} is decided as by a simpler search`, async () => {
    const count = { checked: 0, failed: 0 };
    let missed = 0;
    for (let i = 0; i < 3000; i++) {
      const m = i === 0 && kind === "eventually" ? aroundFairness : randomMachine(kind);
      const right = holds(m) ? "checked" : "failed";
      assert.equal((await explore(toCheck(m), { limit: 1000 })).verdict, right, JSON.stringify(m));
      count[right]++;
      // Only looks at a few states, and tries the rest at random.
      const part = await explore(toCheck(m), { limit: 1 + random(3), samples: 20, seed: 1 + random(1000) });
      if (part.verdict !== "failed" && right === "failed") missed++;
      else if (kind !== "canReach") assert.equal(part.verdict === "failed", right === "failed", JSON.stringify(m));
    }
    assert(count.checked > 100 && count.failed > 100, JSON.stringify(count));
    assert(missed <= count.failed / 100, `random runs missed ${missed} of ${count.failed}`);
  });
}
