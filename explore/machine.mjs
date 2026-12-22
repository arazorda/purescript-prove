// Tries every action in every state a machine can reach, breadth first, so that the
// first broken rule it finds is also the one with the fewest steps. Rules about what
// happens eventually need the whole graph, so they are looked at after that.
//
// A run that breaks one of those goes on forever without what should happen. As there
// are finitely many states, it then ends in a loop, or in a state where it stops.
import { message } from "./message.mjs";

// They would end up between the results.
for (const name of ["log", "info", "warn", "error", "debug"]) console[name] = () => {};

// Pairs of numbers, for each state in turn.
class Edges {
  data = new Int32Array(1024);
  size = 0;
  // Where those of each state start.
  first = [0];

  add(action, target) {
    if (this.size === this.data.length) {
      const larger = new Int32Array(this.size * 2);
      larger.set(this.data);
      this.data = larger;
    }
    this.data[this.size++] = action;
    this.data[this.size++] = target;
  }

  close() {
    this.first.push(this.size);
  }
}

class Search {
  states = [];
  depth = [];
  // The step that first led to each state. Those it starts in have none.
  parent = [];
  via = [];
  cut = [];
  edges = new Edges();
  // Where it is, in case a function of the program throws.
  at = null;

  constructor(machine, limit, onBusy) {
    this.machine = machine;
    this.limit = limit;
    this.onBusy = onBusy;
    this.number = machine.numbering();
    this.told = Date.now();
    const some = (...kinds) => machine.rules.filter((r) => kinds.includes(r.kind));
    this.always = some("always");
    this.eachStep = some("eachStep", "follows");
    this.stops = some("stopsOnlyWhen");
    this.goals = some("canReach");
    this.lasting = some("eventually", "leadsTo", "settles");
    this.fairness = some("fair", "stronglyFair");
    this.limits = some("onlyWhile");
  }

  run() {
    const { machine } = this;
    const broken = (why) => ({ kind: "broken", message: why });
    if (machine.start.length === 0) return broken("it has no state to start in");
    if (machine.actions.length === 0) return broken("it has no actions");
    if (machine.rules.length === this.fairness.length + this.limits.length) return broken("it has no rules to check");
    this.groups = this.fairness.map((r) => ({
      strong: r.kind === "stronglyFair",
      has: machine.actions.map((a) => r.action(a)),
    }));
    for (const [i, g] of this.groups.entries()) {
      if (!g.has.includes(true)) return broken(`one of its \`${this.fairness[i].kind}\` rules is about none of its actions`);
    }
    return this.reach() ?? this.last() ?? { kind: "true", ...this.counts() };
  }

  counts() {
    return { states: this.states.length, limited: this.cut.includes(true) };
  }

  busy() {
    if (Date.now() - this.told < 1000) return;
    this.told = Date.now();
    this.onBusy();
  }

  // The number of a state, and what is wrong with it if it is new.
  visit(state, parent, action) {
    const id = this.number(state)();
    if (id < this.states.length) return { id };
    this.states.push(state);
    this.parent.push(parent);
    this.via.push(action);
    this.depth.push(parent < 0 ? 0 : this.depth[parent] + 1);
    this.at = { state: id };
    for (const r of this.always) {
      if (!r.state(state)) return { id, wrong: { kind: "always", name: r.name, story: this.path(id) } };
    }
    if (parent < 0) {
      for (const r of this.eachStep) {
        if (r.kind !== "follows" || r.state(state)) continue;
        const note = `In the design that is ${r.view(state)}, and it doesn't start there`;
        return { id, wrong: { kind: r.kind, name: r.name, story: [...this.path(id), { note }] } };
      }
    }
    this.goals = this.goals.filter((r) => !r.state(state));
    this.cut.push(!this.limits.every((r) => r.state(state)));
    return { id };
  }

  reach() {
    const { machine, states } = this;
    for (const state of machine.start) {
      this.at = null;
      const { wrong } = this.visit(state, -1, -1);
      if (wrong) return wrong;
    }
    for (let id = 0; id < states.length; id++) {
      if (states.length > this.limit) return { kind: "unfinished", ...this.counts(), states: id };
      this.busy();
      const state = states[id];
      if (!this.cut[id]) {
        for (let a = 0; a < machine.actions.length; a++) {
          this.at = { state: id, action: a };
          const after = machine.step(state)(machine.actions[a]);
          if (after === state) continue;
          const { id: target, wrong } = this.visit(after, id, a);
          if (target === id) continue;
          this.at = { state: id, action: a };
          for (const r of this.eachStep) {
            if (r.step(state)(machine.actions[a])(after)) continue;
            const story = [...this.path(id), this.line(a, id, after)];
            if (r.kind === "follows") story.push({ note: `In the design the last step goes from ${r.view(state)} to ${r.view(after)}, which no action does` });
            return { kind: r.kind, name: r.name, story };
          }
          if (wrong) return wrong;
          this.edges.add(a, target);
        }
        this.at = { state: id };
        if (this.edges.size === this.edges.first[id]) {
          for (const r of this.stops) {
            if (!r.state(state)) return { kind: "stopsOnlyWhen", name: r.name, story: this.path(id) };
          }
        }
      }
      this.edges.close();
    }
    const [goal] = this.goals;
    if (goal) return { kind: "canReach", name: goal.name, ...this.counts() };
  }

  // The steps from a state, as [action, target].
  *steps(id) {
    const { data, first } = this.edges;
    for (let i = first[id]; i < first[id + 1]; i += 2) yield [data[i], data[i + 1]];
  }

  // The rules about what happens eventually.
  last() {
    if (this.lasting.length === 0) return;
    for (const g of this.groups) {
      g.possible = this.states.map((_, id) => {
        for (const [a] of this.steps(id)) if (g.has[a]) return true;
        return false;
      });
    }
    for (const r of this.lasting) {
      const holds = (f) => this.states.map((s, id) => ((this.at = { state: id }), f(s)));
      const good = holds(r.state);
      const since = r.kind === "leadsTo" ? holds(r.since) : null;
      const settles = r.kind === "settles";
      const from = [];
      for (let id = 0; id < this.states.length; id++) if (since ? since[id] : this.depth[id] === 0) from.push(id);
      // What happens after a state it doesn't go on from isn't known.
      const inside = (id) => !this.cut[id] && (settles || !good[id]);
      const found = this.lasso(from.filter(inside), inside, settles ? (id) => !good[id] : null);
      if (found) return { kind: r.kind, name: r.name, ...found };
    }
  }

  // The nearest way to go on forever inside some states, such that every fair group
  // gets its turn, and, if `needs` is given, such a state comes up again and again.
  lasso(sources, inside, needs) {
    // The sources come in order of their depth, because states are numbered that way.
    const distance = new Map();
    const back = new Map();
    const queue = [];
    const add = (id, d, step) => {
      if (distance.has(id)) return;
      distance.set(id, d);
      back.set(id, step);
      queue.push(id);
    };
    for (let head = 0, next = 0; head < queue.length || next < sources.length; ) {
      if (head === queue.length || (next < sources.length && this.depth[sources[next]] <= distance.get(queue[head]))) {
        add(sources[next], this.depth[sources[next]], null);
        next++;
        continue;
      }
      const id = queue[head++];
      for (const [a, target] of this.steps(id)) if (inside(target)) add(target, distance.get(id) + 1, [id, a]);
    }
    queue.sort((a, b) => distance.get(a) - distance.get(b));
    const nearest = (ids) => ids.reduce((a, b) => (distance.get(b) < distance.get(a) ? b : a));

    const way = (id) => {
      const lines = [];
      for (let step; (step = back.get(id)); id = step[0]) lines.unshift(this.line(step[1], step[0], this.states[id]));
      return [...this.path(id), ...lines];
    };
    const stop = queue.find((id) => (!needs || needs(id)) && this.groups.every((g) => !g.possible[id]));
    const loops = this.fairParts(queue, needs).map((part) => ({ part, entry: nearest(part) }));
    const loop = loops.length > 0 ? loops.reduce((a, b) => (distance.get(b.entry) < distance.get(a.entry) ? b : a)) : null;
    if (stop !== undefined && (!loop || distance.get(stop) <= distance.get(loop.entry))) {
      const possible = [...new Set([...this.steps(stop)].map(([a]) => this.machine.showAction(this.machine.actions[a])))];
      const more = possible.length > 3 ? [...possible.slice(0, 3), "..."] : possible;
      const note = possible.length === 0 ? "Nothing else can happen." : `It could go on, but nothing says that it does: ${more.join(", ")}`;
      return { stops: true, story: [...way(stop), { note }] };
    }
    if (loop) {
      const round = this.round(loop.part, loop.entry, needs);
      let id = loop.entry;
      const lines = round.map(([a, target]) => {
        const line = this.line(a, id, this.states[target]);
        id = target;
        return line;
      });
      return { stops: false, story: [...way(loop.entry), { note: "And then this, again and again:" }, ...lines] };
    }
  }

  // Sets of states in which it can go round forever, and be fair.
  fairParts(ids, needs) {
    const found = [];
    const todo = [ids];
    while (todo.length > 0) {
      for (const part of this.components(todo.pop())) {
        this.busy();
        const members = new Set(part);
        const taken = this.groups.map(() => false);
        let steps = 0;
        for (const id of part) {
          for (const [a, target] of this.steps(id)) {
            if (!members.has(target)) continue;
            steps++;
            this.groups.forEach((g, i) => g.has[a] && (taken[i] = true));
          }
        }
        if (steps === 0 || (needs && !part.some(needs))) continue;
        const starved = this.groups.filter((g, i) => !taken[i]);
        if (starved.some((g) => !g.strong && part.every((id) => g.possible[id]))) continue;
        // Without the states where they are possible, it may still be fair.
        const rest = part.filter((id) => !starved.some((g) => g.strong && g.possible[id]));
        if (rest.length === part.length) found.push(part);
        else if (rest.length > 0) todo.push(rest);
      }
    }
    return found;
  }

  // Tarjan's strongly connected components, without recursion.
  components(ids) {
    const members = new Set(ids);
    const index = new Map();
    const low = new Map();
    const open = new Set();
    const stack = [];
    const found = [];
    const enter = (id) => {
      index.set(id, index.size);
      low.set(id, index.get(id));
      stack.push(id);
      open.add(id);
      return { id, at: this.edges.first[id] };
    };
    for (const root of ids) {
      if (index.has(root)) continue;
      const calls = [enter(root)];
      while (calls.length > 0) {
        const call = calls.at(-1);
        const { id } = call;
        if (call.at < this.edges.first[id + 1]) {
          const target = this.edges.data[call.at + 1];
          call.at += 2;
          if (!members.has(target)) continue;
          if (!index.has(target)) calls.push(enter(target));
          else if (open.has(target)) low.set(id, Math.min(low.get(id), index.get(target)));
          continue;
        }
        calls.pop();
        if (calls.length > 0) {
          const above = calls.at(-1).id;
          low.set(above, Math.min(low.get(above), low.get(id)));
        }
        if (low.get(id) !== index.get(id)) continue;
        const part = [];
        for (let last; last !== id; ) {
          part.push((last = stack.pop()));
          open.delete(last);
        }
        found.push(part);
      }
    }
    return found;
  }

  // A way round through one of those sets, back to where it starts.
  round(part, entry, needs) {
    const members = new Set(part);
    const steps = [];
    let at = entry;
    // Goes to the nearest step that will do.
    const go = (wanted) => {
      const back = new Map([[at, null]]);
      for (const id of back.keys()) {
        for (const [a, target] of this.steps(id)) {
          if (!members.has(target)) continue;
          if (wanted(a, target)) {
            const way = [[a, target]];
            for (let step = back.get(id); step; step = back.get(step[0])) way.unshift([step[1], step[2]]);
            steps.push(...way);
            at = target;
            return;
          }
          if (!back.has(target)) back.set(target, [id, a, target]);
        }
      }
    };
    const demands = this.groups.map((g) => {
      const within = part.some((id) => g.possible[id]);
      if (g.strong) return within ? (a) => g.has[a] : null;
      return (a, target) => g.has[a] || !g.possible[target];
    });
    if (needs) demands.push((_, target) => needs(target));
    for (const demand of demands) if (demand && !steps.some(([a, target]) => demand(a, target))) go(demand);
    if (at !== entry || steps.length === 0) go((_, target) => target === entry);
    return steps;
  }

  // How it first got to a state.
  path(id) {
    const lines = [];
    for (; this.parent[id] >= 0; id = this.parent[id]) lines.unshift(this.line(this.via[id], this.parent[id], this.states[id]));
    return [{ state: this.machine.showState(this.states[id]) }, ...lines];
  }

  line(action, before, after) {
    const { showState, showAction, actions } = this.machine;
    return { step: showAction(actions[action]), state: changes(showState(this.states[before]), showState(after)) };
  }

  // The way to where it threw.
  storyAt() {
    const { state, action } = this.at;
    const last = action === undefined ? [] : [{ step: this.machine.showAction(this.machine.actions[action]) }];
    return [...this.path(state), ...last];
  }
}

// The fields of a shown record, or nothing if it isn't one.
export const fields = (text) => {
  if (!text.startsWith("{ ") || !text.endsWith(" }")) return null;
  const found = new Map();
  let depth = 0;
  let start = 2;
  const field = (end) => {
    const part = text.slice(start, end);
    const colon = part.indexOf(": ");
    if (colon > 0) found.set(part.slice(0, colon), part.slice(colon + 2));
    start = end + 2;
  };
  for (let i = 2; i < text.length - 2; i++) {
    const c = text[i];
    if (c === '"') {
      // Strings may contain any of these.
      while (text[++i] !== '"' && i < text.length) if (text[i] === "\\") i++;
    } else if (c === "'" && /^'(\\.[0-9]*|[^\\])'/su.test(text.slice(i))) i += text.slice(i).match(/^'(\\.[0-9]*|[^\\])'/su)[0].length - 1;
    else if ("([{".includes(c)) depth++;
    else if (")]}".includes(c)) depth--;
    else if (c === "," && depth === 0) field(i);
  }
  field(text.length - 2);
  return found;
};

// Only what is different, for records.
const changes = (before, after) => {
  const old = fields(before);
  const now = fields(after);
  if (!old || !now || [...old.keys()].join() !== [...now.keys()].join()) return after;
  const different = [...now].filter(([name, value]) => old.get(name) !== value);
  return different.length > 0 ? different.map(([name, value]) => `${name}: ${value}`).join(", ") : after;
};

export const explore = async (check, limit, onBusy = () => {}) => {
  const search = new Search(
    check((machine) => machine),
    limit,
    onBusy,
  );
  try {
    return search.run();
  } catch (error) {
    if (!search.at) throw error;
    return { kind: "failed", message: message(error), story: search.storyAt() };
  }
};
