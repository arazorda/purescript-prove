import { execFile } from "node:child_process";
import { availableParallelism } from "node:os";
import { fileURLToPath } from "node:url";

// More of them at once would only use up the memory.
let free = Math.ceil(availableParallelism() / 2);
const waiting = [];
const next = () => {
  if (free === 0 || waiting.length === 0) return;
  free--;
  waiting.shift()();
};

export const runImpl = (program, args, fail, done) => {
  waiting.push(() => {
    const child = execFile(program, args, { encoding: "utf8", maxBuffer: 1 << 28 }, (error, stdout, stderr) => {
      free++;
      next();
      // Anything but a number means that it didn't start, or that it was stopped.
      if (error && typeof error.code !== "number") fail(new Error(`Can't run ${program}: ${error.signal ?? error.message}`));
      else done({ status: error?.code ?? 0, stdout, stderr });
    });
    child.stdin?.end();
  });
  next();
};

// Seen from the bundle, which is in `cli/dist`.
export const cliFolder = fileURLToPath(new URL("..", import.meta.url));
