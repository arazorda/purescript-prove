import { execFile } from "node:child_process";
import { availableParallelism } from "node:os";
import path from "node:path";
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
  let child = null;
  let cancelled = false;
  let finished = false;
  const start = () => {
    if (cancelled) {
      free++;
      next();
      return;
    }
    child = execFile(program, args, { encoding: "utf8", maxBuffer: 1 << 28 }, (error, stdout, stderr) => {
      finished = true;
      child = null;
      free++;
      next();
      if (cancelled) return;
      // Anything but a number means that it didn't start, or that it was stopped.
      if (error && typeof error.code !== "number") fail(new Error(`Can't run ${program}: ${error.signal ?? error.message}`));
      else done({ status: error?.code ?? 0, stdout, stderr });
    });
    child.stdin?.end();
  };
  waiting.push(start);
  next();
  return () => {
    if (cancelled || finished) return;
    cancelled = true;
    const index = waiting.indexOf(start);
    if (index !== -1) waiting.splice(index, 1);
    else if (child) child.kill();
  };
};

// Seen from the bundle, which is in `cli/dist`.
export const cliFolder = fileURLToPath(new URL("..", import.meta.url));

export const joinPath = (parts) => path.join(...parts);

export const isInside = (folder) => (file) => {
  const rel = path.relative(path.resolve(folder), path.resolve(file));
  return rel !== "" && rel !== ".." && !rel.startsWith(`..${path.sep}`) && !path.isAbsolute(rel);
};
