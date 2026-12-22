// Compares the orders that are tried with those that happen when random programs of
// timers and steps run on simulated machines that pause at random moments. Prints
// the differences.
import { readFile } from "node:fs";
import { explore } from "../../explore/explorer.mjs";

const problems = [];
let seed = Number(process.argv[2] ?? 1);
const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
const below = (n) => Math.floor(random() * n);

// Every event starts others. Without `after`, it can happen at any time.
let names = 0;
const program = (size) => {
  const root = { starts: [] };
  const all = [root];
  for (let i = 0; i < size; i++) {
    const event = { name: String.fromCharCode(97 + names++ % 26), starts: [] };
    if (random() < 0.75) event.after = [0, 5, 10, 10, 20, 35][below(6)];
    all[below(all.length)].starts.push(event);
    all.push(event);
  }
  return root;
};

const { anyTime } = globalThis[Symbol.for("purs-prove.explorer")];

const tried = async (root, size, options = { limit: 1_000_000 }) => {
  const orders = new Set();
  const test = () => (finished) => () => {
    let order = "";
    const start = (event) => {
      const run = () => {
        order += event.name;
        event.starts.forEach(start);
        if (order.length === size) {
          orders.add(order);
          finished(true)();
        }
      };
      if (event.after === undefined) anyTime(event.name, run);
      else if (event.after === 0) setImmediate(run);
      else setTimeout(run, event.after);
    };
    root.starts.forEach(start);
  };
  const result = await explore(test, options);
  if (options.samples) return orders;
  if (result.kind !== "true") problems.push(`${JSON.stringify(root)}: ${JSON.stringify(result)}`);
  if (result.orders !== orders.size) problems.push(`${JSON.stringify(root)}: ${result.orders} runs for ${orders.size} orders`);
  return orders;
};

// Runs a program in a machine that has `next(pending, now)` to say what happens then.
const simulated = (root, machine) => {
  let now = 0;
  let count = 0;
  let order = "";
  let pending = [];
  const pause = () => (now += random() < 0.5 ? 0 : random() * random() * 60);
  const start = (event) => pending.push({ event, id: count++, start: now, due: now + (event.after ?? random() * random() * 80) });
  const fire = (one) => {
    pending = pending.filter((p) => p !== one);
    order += one.event.name;
    one.event.starts.forEach(start);
  };
  const due = (kind) => pending.filter((p) => p.due <= now && kind(p.event.after));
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
const byDue = (a, b) => a.due - b.due || a.id - b.id;

// Handles what is due in the order it was due, with steps from outside in between.
const plain = ({ due, fire, wait }) => {
  wait();
  const timers = due((after) => !isStep(after)).sort(byDue);
  const outside = due(isStep);
  if (timers.length > 0 && (outside.length === 0 || random() < 0.5)) fire(timers[0]);
  else fire(outside[below(outside.length)]);
};

// The three phases of Node's event loop.
const node = ({ due, fire, wait, pause }) => {
  for (let head; (head = due(isTimer).sort(byDue)[0]); ) {
    for (const one of due((after) => after === head.event.after)) fire(one);
  }
  if (due(isImmediate).length === 0) wait();
  else pause();
  for (const one of due(isStep)) fire(one);
  for (const one of due(isImmediate)) fire(one);
};

let programs = 0;
let found = 0;
let all = 0;
let sampled = 0;
for (let i = 0; i < 150; i++) {
  names = 0;
  const size = 3 + below(4);
  const root = program(size);
  const orders = await tried(root, size);
  // Random runs have to be among them, and see most.
  const some = await tried(root, size, { limit: 1, samples: 200, seed: 1 + below(1000) });
  for (const order of some) if (!orders.has(order)) problems.push(`${JSON.stringify(root)}: ${order} can't happen`);
  sampled += some.size;
  const seen = new Set();
  for (let j = 0; j < 2000; j++) seen.add(simulated(root, plain)).add(simulated(root, node));
  for (const order of seen) if (!orders.has(order)) problems.push(`${JSON.stringify(root)}: ${order} was missed`);
  programs++;
  found += seen.size;
  all += orders.size;
}

if (sampled < all * 0.9) problems.push(`random runs only saw ${sampled} of ${all} orders`);

// Three programs of two steps each can be mixed in 6! / (2! * 2! * 2!) ways.
const chain = (a, b) => ({ name: a, starts: [{ name: b, starts: [] }] });
const mixed = await tried({ starts: [chain("a", "b"), chain("c", "d"), chain("e", "f")] }, 6);
if (mixed.size !== 90) problems.push(`three pairs of steps: ${mixed.size} orders instead of 90`);
// Timers that start together fire by their length.
const sorted = await tried({ starts: [{ name: "a", after: 20, starts: [] }, { name: "b", after: 10, starts: [] }, { name: "c", after: 20, starts: [] }] }, 3);
if ([...sorted].join() !== "bac") problems.push(`three timers: ${[...sorted].join()} instead of bac`);

// `run` gets what to do at the end.
const expect = async (name, kind, orders, run) => {
  const result = await explore(() => (finished) => () => run((ok) => finished(ok)()), { limit: 1000 });
  if (result.kind !== kind || result.orders !== orders) problems.push(`${name}: ${JSON.stringify(result)}`);
};
const step = (name) => new Promise((resolve) => anyTime(name, resolve));

await expect("promises", "true", 2, async (end) => {
  await Promise.all([step("a"), step("b")]);
  end(true);
});
await expect("a race", "false", 2, async (end) => end((await Promise.race([step("a").then(() => "a"), step("b").then(() => "b")])) === "a"));
await expect("a real file", "outside", 1, (end) => readFile("package.json", () => end(true)));
await expect("a rejected promise", "uncaught", 1, async () => {
  await step("a");
  throw new Error("no");
});
await expect("a cancelled step", "true", 1, (end) => {
  const cancel = anyTime("a", () => end(false));
  anyTime("b", () => end(true))
  cancel();
});
await expect("an interval", "true", 1, (end) => {
  let times = 0;
  const id = setInterval(() => {
    if (++times < 3) return;
    clearInterval(id);
    setTimeout(() => end(times === 3), 100);
  }, 10);
});
// Timers never fire early, also by the clock.
await expect("the clock", "true", 1, (end) => {
  const started = Date.now();
  setTimeout(() => setTimeout(() => end(Date.now() - started >= 30 && new Date() - started >= 30), 20), 10);
});
await expect("the same random numbers", "true", 2, async (end) => {
  const n = Math.random();
  await Promise.all([step(`a ${n}`), step("b")]);
  end(true);
});

if (process.argv[3]) process.stderr.write(`${programs} programs, ${all} orders tried, ${found} of them seen, ${sampled} in random runs\n`);
process.stdout.write(problems.slice(0, 10).join("\n"));
