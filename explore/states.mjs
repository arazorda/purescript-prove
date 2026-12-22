// Tries every action in every state a machine can reach, breadth first, so that the
// first broken rule it finds is also the one with the fewest steps. Rules about what
// happens eventually need the whole graph, so they are looked at after that.
//
// A run that breaks one of those goes on forever without what should happen. As there
// are finitely many states, it then ends in a loop, or in a state where it stops.
//
// Machines with too many states are tried in part. States it hasn't gone on from are
// then treated as if nothing was known about them, so what it finds is still right.
import { count, generator, message, numbered, shorten } from "./common.mjs";

// How far a random run goes.
const LENGTH = 300;

// Thrown when a rule is broken. `list` is the actions that lead there.
class Broken {
  constructor(why, story) {
    this.why = why;
    this.list = story.filter((line) => line.step !== undefined).map((line) => line.action);
    this.text = `${why}\n${numbered(story)}`;
  }
}

const brokenBy = (run) => {
  try {
    run();
  } catch (error) {
    if (error instanceof Broken) return error;
    throw error;
  }
};

const NO_RULES = { always: [], eachStep: [], stopsOnlyWhen: [], canReach: [], eventually: [], leadsTo: [], settles: [], fair: [], stronglyFair: [], onlyWhile: [] };

// Follows [previous, action] back from a state. Returns the steps there, as [action, target].
const trail = (back, id) => {
  const steps = [];
  for (let step; (step = back(id)); id = step[0]) steps.push([step[1], id]);
  return { from: id, steps: steps.reverse() };
};

class Search {
  states = [];
  // The step that first led to each state. Those it starts in have none.
  back = [];
  // Where each action leads, as [action, target], for the states it has gone on from.
  steps = [];

  // `goals` are the `canReach` rules that haven't come up yet, in any search.
  constructor(machine, goals) {
    this.machine = machine;
    this.goals = goals;
    this.rules = { ...NO_RULES, ...Object.groupBy(machine.rules, (r) => r.kind) };
    this.number = machine.numbering();
  }

  begin(state) {
    const id = this.visit(state, null);
    for (const r of this.rules.eachStep) if (!r.state(state)) throw new Broken(`"${r.name}" doesn't hold at the start:`, this.path(id));
    return id;
  }

  // The number of a state.
  visit(state, step) {
    const id = this.number(state)();
    if (id < this.states.length) return id;
    this.states.push(state);
    this.back.push(step);
    for (const r of this.rules.always) if (!r.state(state)) throw new Broken(`"${r.name}" doesn't hold:`, this.path(id));
    for (const r of this.goals) if (r.state(state)) this.goals.delete(r);
    return id;
  }

  // Everything it can reach. Returns how many states it has gone on from.
  reach(limit) {
    this.machine.start.forEach((state) => this.begin(state));
    let id = 0;
    for (; id < this.states.length && this.states.length <= limit; id++) this.expand(id);
    return id;
  }

  // Tries every action in a state.
  expand(id) {
    const { machine, rules } = this;
    const state = this.states[id];
    if (this.steps[id] || !rules.onlyWhile.every((r) => r.state(state))) return;
    const steps = [];
    machine.actions.forEach((action, a) => {
      let after;
      try {
        after = machine.step(state)(action);
      } catch (error) {
        throw new Broken(`fails with "${message(error)}":`, [...this.path(id), { action: a, step: machine.showAction(action) }]);
      }
      if (after === state) return;
      const target = this.visit(after, [id, a]);
      if (target === id) return;
      for (const r of rules.eachStep) {
        if (!r.step(state)(action)(after)) throw new Broken(`"${r.name}" doesn't hold for the last step:`, [...this.path(id), ...this.lines(id, [[a, target]])]);
      }
      steps.push([a, target]);
    });
    this.steps[id] = steps;
    if (steps.length > 0) return;
    for (const r of rules.stopsOnlyWhen) if (!r.state(state)) throw new Broken(`no action is possible any more, but "${r.name}" doesn't hold:`, this.path(id));
  }

  // Goes from one state to the next. `choose` gets the steps it can take, and returns
  // the one to take, or nothing to end there.
  walk(start, choose) {
    for (let step, id = this.begin(start); id !== undefined; id = step?.[1]) {
      this.expand(id);
      step = choose(this.steps[id] ?? []);
    }
    this.last();
  }

  // The rules about what happens eventually.
  last() {
    const { rules, machine } = this;
    const lasting = [...rules.eventually, ...rules.leadsTo, ...rules.settles];
    if (lasting.length === 0) return;
    this.groups = [...rules.fair, ...rules.stronglyFair].map((r) => {
      const has = machine.actions.map((a) => r.action(a));
      return { strong: r.kind === "stronglyFair", has, possible: this.states.map((_, id) => this.steps[id]?.some(([a]) => has[a])) };
    });
    for (const r of lasting) {
      const good = this.states.map((s) => r.state(s));
      const settles = r.kind === "settles";
      const from = [...this.states.keys()].filter((id) => (r.kind === "leadsTo" ? r.since(this.states[id]) : !this.back[id]));
      // What happens after a state it doesn't go on from isn't known.
      const inside = (id) => this.steps[id] && (settles || !good[id]);
      this.lasso(`"${r.name}" may never ${settles ? "stay" : "become"} true`, from.filter(inside), inside, (id) => !good[id]);
    }
  }

  // Fails if it can go on forever inside some states, such that every fair group gets its
  // turn, and what is `needed` comes up again and again.
  lasso(why, from, inside, needed) {
    const back = new Map(from.map((id) => [id, null]));
    for (const id of back.keys()) for (const [a, target] of this.steps[id]) if (inside(target) && !back.has(target)) back.set(target, [id, a]);
    const ids = [...back.keys()];
    const way = (id) => {
      const { from, steps } = trail((id) => back.get(id), id);
      return [...this.path(from), ...this.lines(from, steps)];
    };
    const stop = ids.find((id) => needed(id) && this.groups.every((g) => !g.possible[id]));
    if (stop !== undefined) {
      const possible = this.lines(stop, this.steps[stop]).filter((l) => l.step).map((l) => l.step);
      const hint = possible.length > 0 ? [{ text: `Nothing says that it goes on, with ${possible.slice(0, 3).join(" or ")}` }] : [];
      throw new Broken(`${why}, because it can stop here:`, [...way(stop), ...hint]);
    }
    const part = this.fairPart(ids, needed);
    if (!part) return;
    const entry = ids.find((id) => part.has(id));
    throw new Broken(`${why}, because this can go on forever:`, [...way(entry), { text: "And then this, again and again:" }, ...this.lines(entry, this.round(part, entry, needed))]);
  }

  // States in which it can go round forever, and be fair.
  fairPart(ids, needed) {
    const todo = [ids];
    for (const some of todo) {
      for (const part of this.components(some)) {
        const taken = new Set();
        for (const id of part) for (const [a, target] of this.steps[id]) if (part.has(target)) taken.add(a);
        const states = [...part];
        if (taken.size === 0 || !states.some(needed)) continue;
        const starved = this.groups.filter((g) => ![...taken].some((a) => g.has[a]));
        if (starved.some((g) => !g.strong && states.every((id) => g.possible[id]))) continue;
        // Without the states where they are possible, it may still be fair.
        const rest = states.filter((id) => !starved.some((g) => g.strong && g.possible[id]));
        if (rest.length === states.length) return part;
        todo.push(rest);
      }
    }
  }

  // Strongly connected components, by Kosaraju's algorithm.
  components(ids) {
    const left = new Set(ids);
    const before = new Map(ids.map((id) => [id, []]));
    const seen = new Set();
    const order = [];
    for (const root of ids) {
      // A negative number says that all it leads to is done.
      for (const stack = [root]; stack.length > 0; ) {
        const id = stack.pop();
        if (id < 0) order.push(~id);
        else if (!seen.has(id)) {
          seen.add(id);
          stack.push(~id);
          for (const [, target] of this.steps[id]) {
            if (!left.has(target)) continue;
            before.get(target).push(id);
            stack.push(target);
          }
        }
      }
    }
    const found = [];
    for (const root of order.reverse()) {
      if (!left.delete(root)) continue;
      const part = new Set([root]);
      for (const id of part) for (const source of before.get(id)) if (left.delete(source)) part.add(source);
      found.push(part);
    }
    return found;
  }

  // A way round through one of those sets, back to where it starts.
  round(part, entry, needed) {
    const steps = [];
    let at = entry;
    // Goes to the nearest step that will do.
    const go = (wanted) => {
      const back = new Map([[at, null]]);
      for (const id of back.keys()) {
        for (const [a, target] of this.steps[id]) {
          if (!part.has(target)) continue;
          if (wanted(a, target)) {
            steps.push(...trail((id) => back.get(id), id).steps, [a, target]);
            at = target;
            return;
          }
          if (!back.has(target)) back.set(target, [id, a]);
        }
      }
    };
    const demands = this.groups
      .filter((g) => !g.strong || [...part].some((id) => g.possible[id]))
      .map((g) => (a, target) => g.has[a] || (!g.strong && !g.possible[target]));
    for (const demand of [...demands, (_, target) => needed(target)]) if (!steps.some(([a, target]) => demand(a, target))) go(demand);
    if (at !== entry) go((_, target) => target === entry);
    return steps;
  }

  // How it first got to a state.
  path(id) {
    const { from, steps } = trail((id) => this.back[id], id);
    return [{ text: this.machine.showState(this.states[from]) }, ...this.lines(from, steps)];
  }

  lines(id, steps) {
    const { showState, showAction, actions } = this.machine;
    return steps.flatMap(([action, target]) => {
      const text = changes(showState(this.states[id]), showState(this.states[target]));
      id = target;
      return [{ action, step: showAction(actions[action]) }, { text }];
    });
  }
}

// Only what is different, for records.
const changes = (before, after) => {
  const fields = (text) => text.replace(/^{ | }$/g, "").split(/, (?=\w+: )/);
  const old = fields(before);
  const different = fields(after).filter((field, i) => field !== old[i]);
  return after.startsWith("{") && different.length > 0 ? different.join(", ") : after;
};

// Goes on at random. Returns the first thing that is wrong, with as few steps as it can.
const sample = async (machine, goals, samples, random) => {
  for (let i = 0; i < samples; i++) {
    const start = machine.start[random(machine.start.length)];
    const walk = (choose) => brokenBy(() => new Search(machine, goals).walk(start, choose));
    let left = LENGTH;
    const found = walk((steps) => (left-- > 0 ? steps[random(steps.length)] : undefined));
    if (!found) continue;
    return shorten(found, (actions) => {
      // Actions that aren't possible are left out.
      const again = walk((steps) => {
        while (actions.length > 0) {
          const action = actions.shift();
          const step = steps.find(([a]) => a === action);
          if (step) return step;
        }
      });
      return again?.why === found.why ? again : undefined;
    });
  }
};

export const explore = async (check, { limit, samples = 0, seed = 1 }) => {
  const machine = check((m) => m);
  const goals = new Set(machine.rules.filter((r) => r.kind === "canReach"));
  const search = new Search(machine, goals);
  const failed = (text) => ({ verdict: "failed", text });
  let tried;
  const broken = brokenBy(() => {
    tried = search.reach(limit);
    search.last();
  });
  if (broken) return failed(broken.text);
  const amount = count(tried, "state");
  const [missing] = goals;
  if (tried === search.states.length) return missing ? failed(`"${missing.name}" is true in none of the ${amount}`) : { verdict: "checked", text: amount };
  if (samples === 0) {
    return failed(`not finished: nothing is wrong with the first ${amount}, but there are more. Give it fewer actions, limit it with \`onlyWhile\`, raise \`--states\`, or try some of the others with \`--samples\``);
  }
  const found = await sample(machine, goals, samples, generator(seed));
  if (found) return failed(found.text);
  const all = `${amount} and ${count(samples, "random run")}`;
  const [unseen] = goals;
  return unseen ? failed(`"${unseen.name}" hasn't been true in ${all}, but there are more states`) : { verdict: "sampled", text: all };
};
