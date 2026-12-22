import { spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, rmSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { setTimeout } from "node:timers/promises";

export const installed = () => !spawnSync("sqld", ["--version"]).error;

const freePort = async () => {
  const server = createServer().listen(0, "127.0.0.1");
  await once(server, "listening");
  const { port } = server.address();
  server.close();
  await once(server, "close");
  return port;
};

export const startServer = async () => {
  const folder = mkdtempSync(join(tmpdir(), "purs-prove-"));
  const address = `127.0.0.1:${await freePort()}`;
  const server = spawn("sqld", ["--db-path", folder, "--http-listen-addr", address], { stdio: "ignore" });
  const stopped = once(server, "exit");
  // Also when a test crashes.
  process.on("exit", () => {
    server.kill("SIGKILL");
    rmSync(folder, { recursive: true, force: true });
  });
  const url = `http://${address}/v3/pipeline`;
  for (let tries = 1; ; tries++) {
    try {
      await runImpl(url)([["select 1"]])();
      break;
    } catch (error) {
      if (tries === 200 || server.exitCode !== null) throw error;
      await setTimeout(50);
    }
  }
  const stop = async () => {
    server.kill();
    await stopped;
  };
  return { url, stop };
};

// What drivers send for a batch in "immediate" mode.
const batch = (statements) => {
  const last = statements.length + 1;
  const after = (step) => ({ type: "ok", step });
  return {
    type: "batch",
    batch: {
      steps: [
        { stmt: { sql: "begin immediate" } },
        ...statements.map((sql, i) => ({ condition: after(i), stmt: { sql } })),
        { condition: after(last - 1), stmt: { sql: "commit" } },
        { condition: { type: "not", cond: after(last) }, stmt: { sql: "rollback" } },
      ],
    },
  };
};

// Batches one after another, in one request.
export const runImpl = (url) => (batches) => async () => {
  const response = await fetch(url, { method: "POST", body: JSON.stringify({ baton: null, requests: [...batches.map(batch), { type: "close" }] }) });
  if (!response.ok) throw new Error(await response.text());
  const { results } = await response.json();
  return batches.map((statements, i) => {
    if (results[i].type !== "ok") throw new Error(results[i].error.message);
    const { step_results, step_errors } = results[i].response.result;
    const error = step_errors.find((e) => e);
    return {
      error: error ? error.message.replace(/^SQLite error: /, "") : "",
      results: error ? [] : statements.map((_, j) => ({ count: step_results[j + 1].affected_row_count, rows: step_results[j + 1].rows.map((row) => row.map(({ value }) => value ?? "-")) })),
    };
  });
};
