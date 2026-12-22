// Has the JavaScript that keeps something between two steps say when it reads or writes it,
// so that orders.js knows which steps make no difference to each other.
import { registerHooks } from "node:module";
import { fileURLToPath } from "node:url";
import { isFromBackend } from "./backend.js";
import { watchRefs } from "./refs.js";

const write = "$.touch(CELL, true); ";
// Puts something before or after each place that looks like this. The number is how many
// there are.
const before = (code, n, place) => [place, n, (found) => code + found];
const after = (code, n, place) => [place, n, (found) => found + code];
const on = (cell, ...edits) => edits.map(([place, n, edit]) => [place, n, (found) => edit(found).replaceAll("CELL", cell)]);

const edits = {
  "Effect.AVar": on(
    "avar.cell",
    before("this.cell = $.cell(); ", 1, /this\.draining = false;/g),
    after(write, 8, /export function _\w+\([^)]*avar[^)]*\) \{\s*return function \(\) \{/g),
    before(write, 3, /AVar\.deleteCell\(cell\);/g),
  ),
  "Effect.Aff": [
    ...on(
      "supervised",
      before("var supervised = $.cell(); ", 1, /var fibers\s+=\s+\{\};\s*var fiberId\s+=\s+0;/g),
      before(write, 1, /var fid = fiberId\+\+;/g),
      before(write, 1, /count--;\s*delete fibers\[fid\];/g),
      before(write, 1, /return count === 0;/g),
      before(write, 1, /if \(count === 0\) \{\s*return cb\(\);/g),
      before(write, 1, /delete kills\[fid\];/g),
    ),
    ...on(
      "fiber$",
      after("var fiber$ = $.cell(); ", 1, /var runTick = 0;/g),
      after(write, 1, /function run\(localRunTick\) \{/g),
      before(write, 1, /if \(runTick !== localRunTick\) \{/g),
      before(write, 2, /if \(status === COMPLETED\) \{/g),
      before(write, 1, /if \(joins !== null\) \{/g),
      before(write, 1, /return status === SUSPENDED;/g),
      before(write, 1, /if \(status === SUSPENDED\) \{\s*if \(!Scheduler/g),
    ),
    ...on(
      "tree$",
      before("var tree$ = $.cell(); ", 1, /var early\s+=\s+/g),
      before(write, 1, /count--;\s*if \(count === 0\) \{\s*cb\(result\)/g),
      before(write, 2, /delete kills\[kid\];/g),
      before(write, 1, /delete fibers\[fiber\._1\];/g),
      before(write, 1, /interrupt = util\.left\(error\);\s*var innerKills;/g),
    ),
  ],
  // The one way for `ST` to last longer than a step.
  "Control.Monad.ST.Global": [[/var toEffect = .*;/g, 1, () => 'var toEffect = (run) => () => ($.touch("everything", true), run());']],
};

// JavaScript in which nothing outlives a step, or only in the clock, random numbers and
// what else orders.js replaces.
const harmless = new Set(
  `
  Control.Apply Control.Bind Control.Extend Control.Monad.ST.Internal Control.Monad.ST.Uncurried
  Data.Argonaut.Core Data.Argonaut.Parser Data.Array Data.Array.NonEmpty.Internal Data.Array.ST
  Data.Array.ST.Partial Data.Bounded Data.Date Data.DateTime Data.DateTime.Instant Data.Enum
  Data.Eq Data.EuclideanRing Data.Foldable Data.Function.Uncurried Data.Functor
  Data.FunctorWithIndex Data.HeytingAlgebra Data.Int Data.Int.Bits Data.JSDate Data.Lazy
  Data.Nullable Data.Number Data.Number.Format Data.Ord Data.Reflectable Data.Ring
  Data.Semigroup Data.Semiring Data.Show Data.Show.Generic Data.String.CodePoints
  Data.String.CodeUnits Data.String.Common Data.String.Regex Data.String.Unsafe Data.Symbol
  Data.Traversable Data.Unfoldable Data.Unfoldable1 Data.Unit Effect Effect.Console
  Effect.Exception Effect.Now Effect.Random Effect.Uncurried Effect.Unsafe Foreign
  Foreign.Index Foreign.Keys Foreign.Object Foreign.Object.ST Foreign.Object.ST.Unsafe
  Foreign.Object.Unsafe Partial Partial.Unsafe Proof.Concurrent Proof.Database Proof.Network Record.Builder
  Record.Unsafe Record.Unsafe.Union Unsafe.Coerce Unsafe.Reference
  `.split(/\s+/),
);

// The modules that may keep something nobody watches.
export const unwatched = [];

const edited = (source, edits) => {
  let known = true;
  for (const [place, n, edit] of edits) {
    if (source.match(place)?.length !== n) known = false;
    source = source.replace(place, edit);
  }
  return known && source;
};

const folders = new Map();
const fromBackend = (url) => {
  const folder = new URL("..", url).href;
  if (!folders.has(folder)) folders.set(folder, isFromBackend(fileURLToPath(folder)));
  return folders.get(folder);
};

// Nothing if there is nothing to watch, and otherwise how to change the source for that.
const watching = (url) => {
  const [module, file] = url.split("/").slice(-2);
  const byEdits = (source) => edits[module] && edited(source, edits[module]);
  const byRefs = (options) => (source) => watchRefs(source, module, options);
  if (file === "foreign.js") {
    if (module === "Effect.Ref") return byRefs();
    // What `ST` has as a `Ref` looks the same after `purs-backend-es`.
    if (module === "Control.Monad.ST.Internal" && fromBackend(url)) return byRefs();
    return harmless.has(module) ? undefined : byEdits;
  }
  if (file !== "index.js") return;
  // The objects are those of `ST`. For what of that lasts, see backend.js.
  if (fromBackend(url)) return byRefs({ objects: true });
  return module === "Control.Monad.ST.Global" ? byEdits : undefined;
};

registerHooks({
  load(url, context, next) {
    const loaded = next(url, context);
    const watch = watching(url);
    if (!watch) return loaded;
    const source = watch(String(loaded.source));
    if (source) return { ...loaded, source: `const $ = globalThis[Symbol.for("purs-prove.explorer")];\n${source}` };
    unwatched.push(url.split("/").at(-2));
    return loaded;
  },
});
