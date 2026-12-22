// Compares the search through a machine's states with a much simpler one, on small random
// machines. Whether something happens eventually is decided here by trying every set of
// states a run could stay in forever. What the search shows as a counterexample is
// followed step by step, and has to break the rule. Prints what is wrong.
import { explore } from "../../explore/machine.mjs";

const print = (text) => process.stdout.write(text + "\n");
let seed = Number(process.argv[2] ?? 1);
const random = (n) => {
  seed = (seed * 48271) % 2147483647;
  return seed % n;
};
const some = (n, chance) => Array.from({ length: n }, () => random(100) < chance);
const range = (n) => [...Array(n).keys()];

const LASTING = ["eventually", "leadsTo", "settles"];
const RULES = ["always", "eachStep", "follows", "stopsOnlyWhen", "canReach", ...LASTING];

const randomMachine = () => {
  const size = 1 + random(6);
  const actions = 1 + random(4);
  const next = range(size).map((s) => range(actions).map(() => (random(100) < 45 ? s : random(size))));
  const kind = RULES[random(RULES.length)];
  const likely = ["always", "stopsOnlyWhen", "follows"].includes(kind) ? 80 : 35;
  return {
    size,
    actions,
    next,
    start: random(4) === 0 ? [random(size), random(size)] : [random(size)],
    rule: { kind, state: some(size, likely), since: some(size, 40), step: range(size).map(() => some(size, 85)) },
    fair: range(random(4)).map(() => {
      const has = some(actions, 40);
      has[random(actions)] = true;
      return { strong: random(2) === 0, has };
    }),
    inside: random(4) === 0 ? some(size, 75) : null,
  };
};

const toCheck = (m) => {
  const blank = { name: "", state: () => true, since: () => true, step: () => () => () => true, action: () => false, view: String };
  const rules = [
    { ...blank, kind: m.rule.kind, name: "rule", state: (s) => m.rule.state[s.id], since: (s) => m.rule.since[s.id], step: (a) => () => (b) => m.rule.step[a.id][b.id] },
    ...m.fair.map((f) => ({ ...blank, kind: f.strong ? "stronglyFair" : "fair", action: (a) => f.has[a] })),
  ];
  if (m.inside) rules.push({ ...blank, kind: "onlyWhile", state: (s) => m.inside[s.id] });
  return (use) =>
    use({
      // Equal states are different objects, as they are in a program.
      start: m.start.map((id) => ({ id })),
      actions: range(m.actions),
      step: (s) => (a) => ({ id: m.next[s.id][a] }),
      rules,
      showState: (s) => String(s.id),
      showAction: String,
      numbering: () => {
        const known = new Map();
        return (s) => () => known.get(s.id) ?? (known.set(s.id, known.size), known.size - 1);
      },
    });
};

// The simple version.
const facts = (m) => {
  const open = (s) => !m.inside || m.inside[s];
  const steps = range(m.size).map((s) => (open(s) ? range(m.actions).filter((a) => m.next[s][a] !== s).map((a) => ({ s, a, t: m.next[s][a] })) : []));
  const closure = (from, allowed) => {
    const seen = new Set(from.filter(allowed));
    for (let before = -1; before !== seen.size; ) {
      before = seen.size;
      for (const s of [...seen]) for (const { t } of steps[s]) if (allowed(t)) seen.add(t);
    }
    return seen;
  };
  return { open, steps, closure, reached: closure(m.start, () => true) };
};

// Can a run stay in exactly these states forever, going through all of them?
const canStay = (m, { steps, closure }, set) => {
  const within = (s) => set.includes(s);
  const inner = set.flatMap((s) => steps[s].filter((e) => within(e.t)));
  if (set.length > 1 && !set.every((s) => closure([s], within).size === set.length)) return false;
  return m.fair.every((f) => {
    if (inner.some((e) => f.has[e.a])) return true;
    const possible = set.map((s) => steps[s].some((e) => f.has[e.a]));
    return f.strong ? !possible.includes(true) : possible.includes(false);
  });
};

const holds = (m) => {
  const f = facts(m);
  const { kind, state, since, step } = m.rule;
  const reached = [...f.reached];
  if (kind === "always") return reached.every((s) => state[s]);
  if (kind === "canReach") return reached.some((s) => state[s]);
  if (kind === "eachStep") return reached.every((s) => f.steps[s].every((e) => step[s][e.t]));
  if (kind === "follows") return m.start.every((s) => state[s]) && reached.every((s) => f.steps[s].every((e) => step[s][e.t]));
  if (kind === "stopsOnlyWhen") return reached.every((s) => !f.open(s) || f.steps[s].length > 0 || state[s]);
  const allowed = (s) => f.open(s) && (kind === "settles" || !state[s]);
  const from = kind === "leadsTo" ? reached.filter((s) => since[s]) : m.start;
  const there = [...f.closure(from, allowed)];
  for (let bits = 1; bits < 2 ** there.length; bits++) {
    const set = there.filter((_, i) => bits & (1 << i));
    if ((kind !== "settles" || set.some((s) => !state[s])) && canStay(m, f, set)) return false;
  }
  return true;
};

// Follows what the search shows. Returns what is wrong with it.
const follow = (m, result, inPart = false) => {
  const f = facts(m);
  const { kind, state, since, step } = m.rule;
  const mark = result.story.findIndex((l) => l.note !== undefined);
  const lines = result.story.filter((l) => l.note === undefined);
  const states = lines.map((l) => Number(l.state));
  if (!m.start.includes(states[0])) return "doesn't start at a start";
  for (let i = 1; i < states.length; i++) {
    if (!f.steps[states[i - 1]].some((e) => e.a === Number(lines[i].step) && e.t === states[i])) return `can't take step ${i}`;
  }
  const last = states.at(-1);
  const length = states.length - 1;
  if (kind === "always") return state[last] ? "ends in a good state" : !inPart && length !== distance(m, f, (s) => !state[s]) && "isn't the shortest";
  if (kind === "stopsOnlyWhen") return (state[last] || f.steps[last].length > 0) && "ends in a good state";
  if (kind === "eachStep") return step[states.at(-2)][last] && "ends with a good step";
  if (kind === "follows") return (length === 0 ? state[last] : step[states.at(-2)][last]) && "ends with a good step";
  const round = result.stops ? [last] : states.slice(mark - 1);
  if (!result.stops && (round[0] !== last || round.length < 2)) return "doesn't go round";
  if (kind === "settles" && !round.some((s) => !state[s])) return "settles";
  if (kind === "eventually" && states.some((s) => state[s])) return "gets there";
  if (kind === "leadsTo" && !states.some((s, i) => i < mark && since[s] && states.slice(i).every((t) => !state[t]))) return "gets there";
  if (!round.every(f.open)) return "goes through states that are left out";
  const taken = result.stops ? [] : lines.slice(mark).map((l) => Number(l.step));
  for (const g of m.fair) {
    // The same step may be what another action does too.
    const happens = taken.some((_, i) => f.steps[round[i]].some((e) => g.has[e.a] && e.t === round[i + 1]));
    const possible = round.map((s) => f.steps[s].some((e) => g.has[e.a]));
    if (!happens && (g.strong ? possible.includes(true) : !possible.includes(false))) return "isn't fair";
  }
};

const distance = (m, f, wanted) => {
  let level = new Set(m.start);
  for (let d = 0; d <= m.size; d++) {
    if ([...level].some(wanted)) return d;
    level = new Set([...level].flatMap((s) => f.steps[s].map((e) => e.t)));
  }
};

// It can go round between 1 and 2 forever, but only by staying away from 0, where a
// strongly fair action leads out. Random machines are hardly ever like this.
const aroundFairness = {
  size: 4,
  actions: 3,
  next: [[0, 3, 1], [2, 1, 0], [1, 2, 2], [3, 3, 3]],
  start: [1],
  rule: { kind: "eventually", state: [false, false, false, true] },
  fair: [{ strong: false, has: [true, false, false] }, { strong: true, has: [false, true, false] }],
  inside: null,
};

// Only looks at a few states, and tries the rest at random. What it finds then has to be
// wrong too, and it should find most.
const parts = { missed: 0, found: 0 };
const inPart = async (m, right) => {
  const result = await explore(toCheck(m), { limit: 1 + random(3), samples: 20, seed: 1 + random(1000) });
  if (["sampled", "unseen"].includes(result.kind)) {
    // "unseen" counts as failed.
    if (right !== (result.kind === "sampled")) parts.missed++;
    return;
  }
  const wrong =
    right !== (result.kind === "true") ? `should ${right ? "hold" : "fail"} in part`
    : !right && m.rule.kind !== result.kind ? "failed for another reason in part"
    : !right && result.story && follow(m, result, true);
  if (wrong) return `${wrong}: ${JSON.stringify(m)} gave ${JSON.stringify(result)}`;
  if (!right) parts.found++;
};

const count = { good: {}, bad: {} };
let problems = 0;
for (let i = 0; i < 20000 && problems < 5; i++) {
  const m = i === 0 ? aroundFairness : randomMachine();
  const result = await explore(toCheck(m), { limit: 1000 });
  const right = holds(m);
  const tally = right ? count.good : count.bad;
  tally[m.rule.kind] = (tally[m.rule.kind] ?? 0) + 1;
  const wrong =
    right !== (result.kind === "true") ? `should ${right ? "hold" : "fail"}`
    : right ? result.states !== facts(m).reached.size && "found another number of states"
    : m.rule.kind !== result.kind ? "failed for another reason"
    : result.story && follow(m, result);
  if (!wrong) {
    const problem = await inPart(m, right);
    if (!problem) continue;
    problems++;
    print(problem);
    continue;
  }
  problems++;
  print(`${wrong}: ${JSON.stringify(m)} gave ${JSON.stringify(result)}`);
}

// A random run from the start doesn't get this far, but one from where the search stopped
// does.
const chain = {
  size: 151,
  actions: 1,
  next: range(151).map((s) => [Math.min(s + 1, 150)]),
  start: [0],
  rule: { kind: "always", state: range(151).map((s) => s < 150) },
  fair: [],
  inside: null,
};
const far = await explore(toCheck(chain), { limit: 120, samples: 4 });
if (far.kind !== "always" || far.story.length !== 151) print(`150 steps away: ${JSON.stringify(far)}`);

for (const kind of RULES) {
  if (problems === 0 && !(count.good[kind] > 100 && count.bad[kind] > 100)) print(`too few machines for ${kind}: ${JSON.stringify(count)}`);
}
if (problems === 0 && parts.missed > parts.found / 500) print(`random runs miss too much: ${JSON.stringify(parts)}`);
if (process.argv[3]) print(JSON.stringify({ ...count, parts }));
