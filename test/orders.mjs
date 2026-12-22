// Compares the orders that are tried with those that happen when random programs of
// timers and steps run on simulated machines that pause at random moments.
import assert from "node:assert/strict";
import { test } from "node:test";
import { explore } from "../cli/explore/orders.mjs";
import { generator } from "../cli/explore/common.mjs";

const below = generator(1);
const random = () => below(1_000_000) / 1_000_000;

// Every event starts others. Without `after`, it can happen at any time.
const program = (size) => {
  const root = { starts: [] };
  const all = [root];
  for (let i = 0; i < size; i++) {
    const event = { name: String.fromCharCode(97 + i), starts: [] };
    if (random() < 0.75) event.after = [0, 5, 10, 10, 20, 35][below(6)];
    all[below(all.length)].starts.push(event);
    all.push(event);
  }
  return root;
};

const { anyTime } = globalThis[Symbol.for("purs-prove.explorer")];

const tried = async (root, size, options) => {
  const orders = new Set();
  const check = () => (finished) => () => {
    let order = "";
    const start = (event) => {
      const run = () => {
        order += event.name;
        event.starts.forEach(start);
        if (order.length < size) return;
        orders.add(order);
        finished(true)();
      };
      if (event.after === undefined) anyTime(event.name, run);
      else if (event.after === 0) setImmediate(run);
      else setTimeout(run, event.after);
    };
    root.starts.forEach(start);
  };
  return { ...(await explore(check, options)), orders };
};

// Runs a program in a machine that says what happens next.
const simulated = (root, machine) => {
  let now = 0;
  let count = 0;
  let order = "";
  let pending = [];
  const pause = () => (now += random() < 0.5 ? 0 : random() * random() * 60);
  const start = (event) => pending.push({ event, id: count++, due: now + (event.after ?? random() * random() * 80) });
  const fire = (one) => {
    pending = pending.filter((p) => p !== one);
    order += one.event.name;
    one.event.starts.forEach(start);
  };
  const due = (kind) => pending.filter((p) => p.due <= now && kind(p.event.after)).sort((a, b) => a.due - b.due || a.id - b.id);
  const wait = () => {
    if (pending.length > 0) now = Math.max(now, Math.min(...pending.map((p) => p.due)));
    pause();
  };
  root.starts.forEach(start);
  while (pending.length > 0) machine({ due, fire, wait, pause });
  return order;
};
const isTimer = (after) => after > 0;
const isStep = (after) => after === undefined;
const isImmediate = (after) => after === 0;

// Handles what is due in the order it was due, with steps from outside in between.
const plain = ({ due, fire, wait }) => {
  wait();
  const timers = due((after) => !isStep(after));
  const outside = due(isStep);
  if (timers.length > 0 && (outside.length === 0 || random() < 0.5)) fire(timers[0]);
  else fire(outside[below(outside.length)]);
};

// The three phases of Node's event loop.
const node = ({ due, fire, wait, pause }) => {
  for (let head; (head = due(isTimer)[0]); ) due((after) => after === head.event.after).forEach(fire);
  if (due(isImmediate).length === 0) wait();
  else pause();
  due(isStep).forEach(fire);
  due(isImmediate).forEach(fire);
};

test("every order that can happen is tried once, and random runs see most of them", async () => {
  let all = 0;
  let sampled = 0;
  for (let i = 0; i < 150; i++) {
    const size = 3 + below(4);
    const root = program(size);
    const { orders, ...result } = await tried(root, size, { limit: 1_000_000 });
    assert.deepEqual(result, { verdict: "checked", text: `${orders.size} order${orders.size === 1 ? "" : "s"}` });
    const some = await tried(root, size, { limit: 1, samples: 200, seed: 1 + below(1000) });
    const seen = new Set(some.orders);
    for (let j = 0; j < 2000; j++) seen.add(simulated(root, plain)).add(simulated(root, node));
    assert.deepEqual([...seen.difference(orders)], [], JSON.stringify(root));
    sampled += some.orders.size;
    all += orders.size;
  }
  assert(sampled > all * 0.9, `random runs only saw ${sampled} of ${all} orders`);
});

// `run` gets what to do at the end.
const ends = (name, expected, run) =>
  test(name, async () => {
    const { text } = await explore(() => (finished) => () => run((ok) => finished(ok)()), { limit: 1000 });
    assert.match(text, expected);
  });

ends("what is cancelled doesn't happen", /^1 order$/, (end) => {
  const cancel = anyTime("a", () => end(false));
  anyTime("b", () => end(true));
  cancel();
});
ends("an interval repeats until it is cleared", /^1 order$/, (end) => {
  let times = 0;
  const id = setInterval(() => {
    if (++times < 3) return;
    clearInterval(id);
    setTimeout(() => end(times === 3), 100);
  }, 10);
});
ends("timers never fire early by the clock", /^1 order$/, (end) => {
  const started = Date.now();
  setTimeout(() => setTimeout(() => end(Date.now() - started >= 30 && new Date() - started >= 30), 20), 10);
});
ends("random numbers are the same in each run", /^3 orders$/, (end) => {
  anyTime(`a ${Math.random()}`, () => anyTime("c", () => {}));
  anyTime("b", () => end(true));
});
