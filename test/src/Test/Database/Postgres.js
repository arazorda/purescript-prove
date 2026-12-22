import { execFileSync, spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import pg from "pg";

export const installed = () => !spawnSync("initdb", ["--version"]).error;

export const startServer = async () => {
  const folder = mkdtempSync(join(tmpdir(), "purs-prove-"));
  const data = join(folder, "data");
  execFileSync("initdb", ["-D", data, "-U", "test", "-A", "trust", "-N"], { stdio: "ignore" });
  // Not in the background, so that it also stops when somebody interrupts the tests.
  const server = spawn("postgres", ["-D", data, "-k", folder, "-c", "listen_addresses=", "-c", "deadlock_timeout=10ms", "-c", "fsync=off"], { stdio: ["ignore", "ignore", "pipe"] });
  const stopped = once(server, "exit");
  for await (const line of server.stderr) if (String(line).includes("ready to accept connections")) break;
  // Also when a test crashes.
  process.on("exit", () => {
    server.kill("SIGQUIT");
    rmSync(folder, { recursive: true, force: true });
  });
  const stop = async () => {
    server.kill("SIGINT");
    await stopped;
  };
  return { folder, stop };
};

export const connect = (folder) => async () => {
  const client = new pg.Client({ host: folder, user: "test", database: "postgres" });
  await client.connect();
  return client;
};

export const close = (client) => () => client.end();

export const queryImpl = (client) => (text) => async () => {
  try {
    // There is one for each statement, if there are several.
    const { rowCount, rows } = [await client.query({ text, rowMode: "array" })].flat().at(-1);
    return { count: rowCount ?? 0, rows: rows.map((row) => row.map(String)) };
  } catch (error) {
    throw new Error(error.code ?? error.message);
  }
};
