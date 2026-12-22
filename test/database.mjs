// Runs random transactions in every order, in Proof.Database and in a Postgres of its own.
import assert from "node:assert/strict";
import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import pg from "pg";
import { generator } from "../cli/explore/common.mjs";

const below = generator(Number(process.env.SEED ?? 1));
const RUNS = Number(process.env.RUNS ?? 120);
const levels = ["ReadCommitted", "RepeatableRead", "Serializable"];

const start = [[1, 1], [2, 2], [3, 3]];
const statement = () => {
  const [kind, a, b] = ["SSFUURDICC"[below(10)], 1 + below(3), 1 + below(4)];
  return { kind, a: "IC".includes(kind) ? 1 + below(5) : a, b };
};
const cases = Array.from({ length: RUNS }, () => {
  const many = below(4) === 0;
  const programs = Array.from({ length: many ? 3 : 2 }, () => Array.from({ length: 1 + below(many ? 2 : 3) }, statement));
  return { level: levels[below(3)], unique: below(2) === 0, programs };
});

const shown = (rows) => rows.map(({ id, n }) => `${id}:${n}`).sort().join(",");

// Every order of statements, where one that has to wait lets others go first.
const inPostgres = async (folder) => {
  const connect = async () => {
    const client = new pg.Client({ host: folder, user: "test", database: "postgres" });
    await client.connect();
    return client;
  };
  const sql = ({ kind, a, b }, t) => ({
    S: `select id, n from ${t} where n = ${a}`,
    F: `select id, n from ${t} where n = ${a} for update`,
    U: `update ${t} set n = ${b} where n = ${a}`,
    R: `update ${t} set n = ${b} where id = ${a}`,
    D: `delete from ${t} where n = ${a}`,
    I: `insert into ${t} values (${a}, ${b})`,
    C: `insert into ${t} values (${a}, ${b}) on conflict do nothing`,
  })[kind];
  const failures = { 40001: "could not serialize access", "40P01": "deadlock detected", 23505: "duplicate key in t" };
  const results = [];
  const todo = cases.entries();
  const worker = async (_, w) => {
    const t = `t${w}`;
    const main = await connect();
    const clients = await Promise.all([connect(), connect(), connect()]);
    const pids = await Promise.all(clients.map(async (c) => (await c.query("select pg_backend_pid() as pid")).rows[0].pid));
    const run = async ({ level, unique, programs }, given) => {
      await main.query(`drop table if exists ${t}; create table ${t} (id int primary key, n int ${unique ? "unique" : ""}); insert into ${t} values ${start.map((r) => `(${r})`)}`);
      const all = programs.map((program, i) => ({ client: clients[i], pid: pids[i], log: "", todo: program.map((s) => ({ ...s, sql: sql(s, t) })) }));
      await Promise.all(all.map((x) => x.client.query(`begin isolation level ${level.replace(/(?<=[a-z])(?=[A-Z])/, " ")}`)));
      const choices = [];
      for (;;) {
        const free = all.filter((x) => !x.busy && !x.over);
        const busy = all.filter((x) => x.busy);
        if (free.length === 0 && busy.length === 0) break;
        if (free.length === 0) await Promise.race(busy.map((x) => x.busy));
        else {
          // There can be fewer than the last time, when Postgres failed another one of a deadlock.
          const taken = Math.min(given[choices.length] ?? 0, free.length - 1);
          choices.push({ taken, count: free.length });
          const x = free[taken];
          const next = x.todo.shift();
          x.busy = (async () => {
            try {
              const { rows, rowCount } = await x.client.query(next?.sql ?? "commit");
              if (next) x.log += `${"SF".includes(next.kind) ? shown(rows) : rowCount};`;
              else x.over = true;
            } catch (error) {
              x.log = `failed: ${failures[error.code] ?? error}`;
              x.over = true;
              await x.client.query("rollback");
            }
            x.busy = undefined;
          })();
        }
        // Goes on once each of them is done or waits for another.
        for (;;) {
          const pids = all.filter((x) => x.busy).map((x) => x.pid);
          if (pids.length === 0) break;
          const { rows } = await main.query("select bool_and(cardinality(pg_blocking_pids(p)) > 0) as wait from unnest($1::int[]) p", [pids]);
          if (rows[0].wait) break;
        }
      }
      return { choices, end: `${all.map((x) => x.log).join(" | ")} => ${shown((await main.query(`select id, n from ${t}`)).rows)}` };
    };
    for (const [i, c] of todo) {
      const ends = new Set();
      const orders = [[]];
      for (const given of orders) {
        const { choices, end } = await run(c, given);
        ends.add(end);
        for (let at = given.length; at < choices.length; at++) {
          for (let other = 1; other < choices[at].count; other++) orders.push([...choices.slice(0, at).map((x) => x.taken), other]);
        }
      }
      results[i] = ends;
    }
    await Promise.all([main, ...clients].map((c) => c.end()));
  };
  await Promise.all(Array.from({ length: 4 }, worker));
  return results;
};

const inModel = async () => {
  const { explore } = await import("../cli/explore/orders.mjs");
  await import("../cli/explore/watch.mjs");
  const load = (module) => import(`../output/${module}/index.js`);
  const [Aff, Db, Par, { ordInt }, { Right }] = await Promise.all(["Effect.Aff", "Proof.Database", "Control.Parallel", "Data.Ord", "Data.Either"].map(load));
  const { eqInt } = await load("Data.Eq");
  const { traversableArray } = await load("Data.Traversable");
  const bind = Aff.bindAff.bind;
  const effect = Aff.monadEffectAff.liftEffect;
  const statements = {
    S: ({ a }) => [Db.select, (r) => r.n === a],
    F: ({ a }) => [Db.selectForUpdate, (r) => r.n === a],
    U: ({ a, b }) => [Db.update, (r) => r.n === a, (r) => ({ ...r, n: b })],
    R: ({ a, b }) => [Db.update, (r) => r.id === a, (r) => ({ ...r, n: b })],
    D: ({ a }) => [Db["delete"], (r) => r.n === a],
    I: ({ a, b }) => [Db.insert, { id: a, n: b }],
    C: ({ a, b }) => [Db.insertIfNew, { id: a, n: b }],
  };
  const results = [];
  for (const { level, unique, programs } of cases) {
    const ends = new Set();
    const program = bind(Db.newDatabase)((db) => {
      const uniques = unique ? [Db.unique(eqInt)((r) => r.n)] : [];
      return bind(Db.table(ordInt)(db)("t")((r) => r.id)(uniques)(start.map(([id, n]) => ({ id, n }))))((t) => {
        const run = (statementsLeft) => bind(effect(() => ({ log: "" })))((own) => {
          const body = (tx) => statementsLeft.reduceRight((rest, s) => {
            const [f, ...args] = statements[s.kind](s);
            return bind(args.reduce((g, arg) => g(arg), f(ordInt)(tx)(t)))((result) => {
              own.log += `${"SF".includes(s.kind) ? shown(result) : s.kind === "I" ? 1 : Number(result)};`;
              return rest;
            });
          }, Aff.applicativeAff.pure(undefined));
          return bind(Aff.attempt(Db.transaction(db)(Db[level].value)(body)))((e) => Aff.applicativeAff.pure(e instanceof Right ? own.log : `failed: ${e.value0.message}`));
        });
        return bind(Par.parTraverse(Aff.parallelAff)(Aff.applicativeParAff)(traversableArray)(run)(programs))((logs) => effect(() => ends.add(`${logs.join(" | ")} => ${shown(Db.rows(t)())}`)));
      });
    });
    const { verdict, text } = await explore((failed) => (finished) => Aff.runAff_((e) => (e instanceof Right ? finished(true) : failed(e.value0)))(program), { limit: 100_000, skip: true });
    assert.equal(verdict, "checked", text);
    results.push(ends);
  }
  return results;
};

const missing = spawnSync("initdb", ["--version"]).error && "needs Postgres (initdb and postgres)";
test("transactions end as they can end in Postgres", { skip: missing }, async () => {
  const folder = mkdtempSync(join(tmpdir(), "purs-prove-"));
  const data = join(folder, "data");
  execFileSync("initdb", ["-D", data, "-U", "test", "-A", "trust", "-N"], { stdio: "ignore" });
  // Not in the background, so that it also stops when somebody interrupts the tests.
  const server = spawn("postgres", ["-D", data, "-k", folder, "-c", "listen_addresses=", "-c", "deadlock_timeout=10ms", "-c", "fsync=off"], { stdio: ["ignore", "ignore", "pipe"] });
  const stopped = once(server, "exit");
  let real;
  try {
    for await (const line of server.stderr) if (String(line).includes("ready to accept connections")) break;
    real = await inPostgres(folder);
  } finally {
    server.kill("SIGINT");
    await stopped;
    rmSync(folder, { recursive: true });
  }
  // After Postgres, because this replaces timers.
  const model = await inModel();
  const count = { same: 0, more: 0 };
  cases.forEach((c, i) => {
    const about = JSON.stringify(c);
    // Of three that get in each other's way, Postgres may fail two where the model fails one:
    // those that wait for the same row also wait for each other, and it doesn't take it back
    // when it has decided to fail one.
    const given = c.level === "Serializable" ? /deadlock|serialize/g : /deadlock/g;
    const less = [...real[i].difference(model[i])].filter((end) => (end.match(given)?.length ?? 0) < 2);
    assert.deepEqual(less, [], `only in Postgres: ${about}`);
    // Postgres could fail another one of a deadlock, and doesn't have to fail all those that
    // it fails to be on the safe side. It may also notice what
    // an "on conflict" has seen, which the model leaves out.
    const more = [...model[i].difference(real[i])];
    const allowed = c.level !== "Serializable" ? /deadlock/ : c.programs.flat().some((s) => s.kind === "C") ? /./ : /deadlock|serialize/;
    assert.deepEqual(more.filter((end) => !allowed.test(end)), [], `not in Postgres: ${about}`);
    count[more.length > 0 ? "more" : "same"]++;
  });
  if (process.env.RUNS) process.stdout.write(`${JSON.stringify(count)}\n`);
});
