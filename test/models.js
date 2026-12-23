// Compares what `cli/lean/Models.lean` says about PureScript's libraries with the libraries.
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { test } from "node:test";
import { promisify } from "node:util";
import { generator } from "../cli/explore/common.js";

const load = async (name) => ({ ...(await import(`../output/${name}/foreign.js`).catch(() => ({}))), ...(await import(`../output/${name}/index.js`)) });
const { Just, Nothing } = await load("Data.Maybe");
const { LT, EQ, GT } = await load("Data.Ordering");
const { Cons, Nil, functorList, foldableList } = await load("Data.List.Types");
const inside = { "Data.List.Types.listMap": functorList.map, "Data.List.Types.foldableList.foldr": foldableList.foldr };

const random = generator(1);
const pick = (xs) => xs[random(xs.length)];
const many = (n, make) => Array.from({ length: random(n) }, make);

// How to make a value, write it in Lean, and print it the way the Lean code below does.
const int = {
  type: "JSInt",
  make: () => pick([random(8) - 4, random(100) - 50, (random(65536) * 65536 + random(65536)) | 0, 2147483647, -2147483648, -0, 2147483648, 2147483649, 4294967294, 4294967295, -2147483649, -4294967295]),
  lean: (n) => Object.is(n, -0) ? "JSInt.negZero" : n < -2147483648 || n > 2147483647 ? "(JSInt.ofInt (" + n + "))" : `(${n} : JSInt)`,
  text: (n) => Object.is(n, -0) ? "-0" : String(n),
};
const small = { ...int, make: () => random(12) - 3 };
const bool = { text: String };
const bits = (x) => new BigUint64Array(Float64Array.of(x).buffer)[0];
const number = { make: () => pick([random(100) - 50, 2147483647, 2147483648, random(1000) / 8 - 60, 0.5, -0.5, -0.2, 0.49999999999999994, 9007199254740991, -0.0, NaN]), lean: (x) => `(Float.ofBits ${bits(x)})`, text: (x) => `${bits(x)}` };
const char = { type: "UInt16", make: () => pick("ab,1f \n\x01\"\\'\x7f\u3000\ud83d\ude00"), lean: (c) => `(${c.charCodeAt(0)} : UInt16)`, text: (c) => `${c.charCodeAt(0)}` };
const array = (item) => ({ type: `List ${item.type}`, make: () => many(9, item.make), lean: (xs) => `([${xs.map(item.lean).join(", ")}] : List (${item.type}))`, text: (xs) => `[${xs.map(item.text).join(", ")}]` });
const units = (s) => Array.from({ length: s.length }, (_, i) => s[i]);
const string = (make) => ({ type: "List UInt16", make, lean: (s) => array(char).lean(units(s)), text: (s) => array(char).text(units(s)) });
const text = string(() => many(7, () => pick(["a", "b", "ab", "aa", ",", "😀", "\ud83d", "\ude00", " ", "\n", "\x01", "1", '"', "\\", "\u3000", "\x7f"])).join(""));
const part = string(() => many(3, () => pick(["a", "b", "ab", "aa"])).join(""));
const maybe = (item) => ({ text: (x) => (x === Nothing.value ? "Nothing" : `Just ${item.text(x.value0)}`) });
const record = (fields) => ({ text: (x) => Object.keys(fields).sort().map((k) => fields[k].text(x[k])).join(" & ") });
const listed = (xs) => (xs === Nil.value ? [] : [xs.value0, ...listed(xs.value1)]);
const list = {
  make: () => array(int).make().reduceRight((tail, head) => new Cons(head, tail), Nil.value),
  lean: (xs) => listed(xs).reduceRight((tail, head) => `(.Cons ${int.lean(head)} ${tail})`, "(.Nil : «PS-».Data.List.Types.List JSInt)"),
  text: (xs) => array(int).text(listed(xs)),
};
const the = (lean, js) => ({ make: () => js, lean: () => lean });
const isSmall = the("(fun x : JSInt => x < 3)", (x) => x < 3);
const halves = the("(fun x : JSInt => if x < 3 then .Nothing else .Just (JSInt.word (Int32.ofInt (x.toInt / 2))))", (x) => (x < 3 ? Nothing.value : new Just(Math.trunc(x / 2))));
const near = the("(fun x y : JSInt => x.toInt.tdiv 8 = y.toInt.tdiv 8)", (x) => (y) => Math.trunc(x / 8) === Math.trunc(y / 8));
// Not a real order, so that it shows which elements are compared, and in which order.
const compare = the("(fun x y : JSInt => if x.toInt.tmod 7 < y.toInt.tmod 5 then .LT else if x.toInt.tmod 7 = y.toInt.tmod 5 then .EQ else .GT)", (x) => (y) => (x % 7 < y % 5 ? LT.value : x % 7 === y % 5 ? EQ.value : GT.value));
const minus = the("(fun x y : JSInt => x - y)", (x) => (y) => (x - y) | 0);

const ints = array(int);
const index = { ...int, make: () => pick([small.make(), int.make()]) };
const functions = {
  "Data.Semiring.intAdd": [int, int, int],
  "Data.Ring.intSub": [int, int, int],
  "Data.Semiring.intMul": [int, int, int],
  "Data.EuclideanRing.intDegree": [int, int],
  "Data.EuclideanRing.intDiv": [int, int, int],
  "Data.EuclideanRing.intMod": [int, int, int],
  "Data.Int.quot": [int, int, int],
  "Data.Int.rem": [int, int, int],
  "Data.Int.toNumber": [int, number],
  "Data.Int.fromNumber": [number, maybe(int)],
  "Data.Number.floor": [number, number],
  "Data.Number.ceil": [number, number],
  "Data.Number.trunc": [number, number],
  "Data.Number.round": [number, number],
  "Data.Int.Bits.shl": [int, int, int],
  "Data.Int.Bits.shr": [int, int, int],
  "Data.Int.Bits.zshr": [int, int, int],
  "Data.Enum.fromCharCode": [int, char],
  "Data.Array.length": [ints, int],
  "Data.FunctorWithIndex.mapWithIndexArray": [the("(fun i (_ : JSInt) => i)", (i) => (_) => i), ints, ints],
  "Data.Array.index": [ints, index, maybe(int)],
  "Data.Array.insertAt": [index, int, ints, maybe(ints)],
  "Data.Array.deleteAt": [index, ints, maybe(ints)],
  "Data.Array.updateAt": [index, int, ints, maybe(ints)],
  "Data.Array.find": [isSmall, ints, maybe(int)],
  "Data.Array.findIndex": [isSmall, ints, maybe(int)],
  "Data.Array.findLastIndex": [isSmall, ints, maybe(int)],
  "Data.Array.findMap": [halves, ints, maybe(int)],
  "Data.Array.uncons": [ints, maybe(record({ head: int, tail: ints }))],
  "Data.Array.init": [ints, maybe(ints)],
  "Data.Array.last": [ints, maybe(int)],
  "Data.Array.unsnoc": [ints, maybe(record({ init: ints, last: int }))],
  "Data.Array.range": [{ ...small, make: () => pick([-0, small.make()]) }, small, ints],
  "Data.Array.replicate": [small, int, ints],
  "Data.Array.slice": [index, index, ints, ints],
  "Data.Array.partitionImpl": [isSmall, ints, record({ yes: ints, no: ints })],
  "Data.Array.deleteBy": [near, int, ints, ints],
  "Data.Array.intersperse": [int, ints, ints],
  "Data.Array.scanl": [minus, int, ints, ints],
  "Data.Array.scanr": [minus, int, ints, ints],
  "Data.Array.groupBy": [near, ints, array(ints)],
  "Data.Array.sortBy": [compare, ints, ints],
  "Data.Array.nubByEq": [near, ints, ints],
  "Data.Array.nubBy": [compare, ints, ints],
  "Data.List.Types.listMap": [the("(fun x : JSInt => x + 1)", (x) => (x + 1) | 0), list, list],
  "Data.List.Types.foldableList.foldr": [minus, int, list, int],
  "Data.List.length": [list, int],
  "Data.List.filter": [isSmall, list, list],
  "Data.List.mapMaybe": [halves, list, list],
  "Data.String.CodeUnits.take": [small, text, text],
  "Data.String.CodeUnits.drop": [small, text, text],
  "Data.String.CodeUnits.slice": [small, small, text, text],
  "Data.String.CodeUnits.charAt": [index, text, maybe(char)],
  "Data.String.CodeUnits.toChar": [text, maybe(char)],
  "Data.String.CodeUnits.splitAt": [index, text, record({ before: text, after: text })],
  "Data.String.CodeUnits.countPrefix": [the("(fun c => c < 100)", (c) => c < "d"), text, int],
  "Data.String.CodeUnits.indexOf": [part, text, maybe(int)],
  "Data.String.CodeUnits.indexOf'": [part, small, text, maybe(int)],
  "Data.String.CodeUnits.lastIndexOf": [part, text, maybe(int)],
  "Data.String.CodeUnits.lastIndexOf'": [part, small, text, maybe(int)],
  "Data.String.Common.split": [part, text, array(text)],
  "Data.String.Common.joinWith": [part, array(text), text],
  "Data.String.Common.replace": [part, text, text, text],
  "Data.String.Common.replaceAll": [part, text, text, text],
  "Data.String.Common.trim": [text, text],
  "Data.String.CodePoints.toCodePointArray": [text, ints],
  "Data.String.CodePoints.codePointAt": [index, text, maybe(int)],
  "Data.String.CodePoints.countPrefix": [the("(fun c => c < 100)", (c) => c < 100), text, int],
  "Data.String.CodePoints.length": [text, int],
  "Data.String.CodePoints.take": [small, text, text],
  "Data.Show.showIntImpl": [int, text],
  "Data.Show.showCharImpl": [char, text],
  "Data.Show.showStringImpl": [text, text],
};

const printing = `class Text (A : Type) where text : A → String
open Text
instance : Text JSInt := ⟨fun x => if x = .negZero then "-0" else toString x.toInt⟩
instance : Text Float := ⟨fun x => toString x.toBits⟩
instance : Text UInt16 := ⟨fun x => toString x⟩
instance {A : Type} [Text A] : Text (List A) := ⟨fun xs => "[" ++ ", ".intercalate (xs.map text) ++ "]"⟩
instance {A : Type} [Text A] : Text («PS-».Data.Maybe.Maybe A) := ⟨fun | .Nothing => "Nothing" | .Just x => "Just " ++ text x⟩
instance {A B : Type} [Text A] [Text B] : Text («PS-».«{no, yes}» A B) := ⟨fun x => text x.no ++ " & " ++ text x.yes⟩
instance {A B : Type} [Text A] [Text B] : Text («PS-».«{after, before}» A B) := ⟨fun x => text x.after ++ " & " ++ text x.before⟩
instance {A B : Type} [Text A] [Text B] : Text («PS-».«{head, tail}» A B) := ⟨fun x => text x.head ++ " & " ++ text x.tail⟩
instance {A B : Type} [Text A] [Text B] : Text («PS-».«{init, last}» A B) := ⟨fun x => text x.init ++ " & " ++ text x.last⟩
def items {A : Type} : «PS-».Data.List.Types.List A → List A | .Nil => [] | .Cons x xs => x :: items xs
instance {A : Type} [Text A] : Text («PS-».Data.List.Types.List A) := ⟨fun xs => text (items xs)⟩`;

test("the models give what the libraries give", async () => {
  const cases = [];
  for (const [name, [...types]] of Object.entries(functions)) {
    const [, home, short] = name.match(/^((?:[A-Z]\w*\.)+)(.*)$/);
    const f = inside[name] ?? (await load(home.slice(0, -1)))[short.replace("'", "$prime")];
    const result = types.pop();
    for (let i = 0; i < 100; i++) {
      const args = types.map((t) => t.make());
      const value = f.length > 1 ? f(...args) : args.reduce((g, x) => g(x), f);
      cases.push({ lean: `«PS-».${home}«${short}» ${types.map((t, k) => t.lean(args[k])).join(" ")}`, js: result.text(value) });
    }
  }
  // Sparse arrays let us read both boundaries in constant space. Intercept
  // slice for init/unsnoc so no billion-element result is constructed.
  const arrays = await load("Data.Array");
  for (const size of [2147483647, 2147483648, 2147483649, 2147483650, 4294967294, 4294967295]) {
    const xs = new Array(size);
    const last = size - 1;
    xs[last] = 42;
    const found = arrays.findLastIndex(() => true)(xs).value0;
    assert.equal(found, last);
    assert.equal(arrays.index(xs)(found).value0, 42);
    assert.equal(arrays.index(xs)(size), Nothing.value);
    cases.push({ lean: "JSInt.ofSize " + size, js: int.text(arrays.length(xs)) });
    cases.push({ lean: "JSInt.ofSize " + last, js: int.text(found) });
    cases.push({ lean: "if «PS-».js.lastFits " + last + " then (1 : JSInt) else 0", js: arrays.last(xs) === Nothing.value ? "0" : "1" });
    xs.slice = (start, end) => {
      assert.equal(start, 0);
      return { length: end < 0 ? size + end : end };
    };
    cases.push({ lean: "JSInt.ofSize («PS-».js.initEnd " + last + ")", js: int.text(arrays.init(xs).value0.length) });
    assert.equal(arrays.unsnoc(xs) === Nothing.value, arrays.last(xs) === Nothing.value);
  }
  const { intDiv } = await load("Data.EuclideanRing");
  const { intAdd, intMul } = await load("Data.Semiring");
  const { toNumber } = await load("Data.Int");
  for (const x of [-4294967295, -2147483648, -1, -0, 0, 1, 2147483648, 4294967294, 4294967295]) {
    for (const y of [-4294967295, -5, -1, -0, 0, 1, 5, 2147483648, 4294967295]) {
      cases.push({ lean: "«PS-».Data.Semiring.intMul " + int.lean(x) + " " + int.lean(y), js: int.text(intMul(x)(y)) });
      const q = intDiv(x)(y);
      const expr = "(«PS-».Data.EuclideanRing.intDiv " + int.lean(x) + " " + int.lean(y) + ")";
      cases.push({ lean: expr, js: int.text(q) });
      cases.push({ lean: "«PS-».Data.Int.toNumber " + expr, js: number.text(toNumber(q)) });
      cases.push({ lean: "«PS-».Data.Semiring.intAdd " + expr + " 0", js: int.text(intAdd(q)(0)) });
    }
  }
  const { zshr } = await load("Data.Int.Bits");
  for (const x of [0, 1, -1, -8, 123456789, -123456789, 2147483647, -2147483648]) {
    for (const y of [-33, -32, -1, 0, 1, 2, 16, 31, 32, 33, 64, 2147483647, -2147483648]) {
      cases.push({
        lean: `«PS-».Data.Int.Bits.«zshr» ${int.lean(x)} ${int.lean(y)}`,
        js: int.text(zshr(x)(y)),
      });
    }
  }
  // Many small definitions compile much faster than one big one or thousands of commands.
  const size = 40;
  const chunks = Array.from({ length: Math.ceil(cases.length / size) }, (_, k) => {
    const texts = cases.slice(k * size, (k + 1) * size).map((c) => `text (${c.lean})`);
    return `def c${k} (_ : Unit) : List String := [${texts.join(",\n ")}]\n#eval IO.println ("\\n".intercalate (c${k} ()))`;
  });
  mkdirSync(".purs-prove", { recursive: true });
  const models = ["Models", "Arithmetic", "Tactics"].map(name => readFileSync("cli/lean/" + name + ".lean", "utf8")).join("\n");
  const toolchain = readFileSync("cli/lean/lean-toolchain", "utf8").trim();
  const share = Math.ceil(chunks.length / 4);
  const outputs = await Promise.all(
    [0, 1, 2, 3].map(async (n) => {
      const file = `.purs-prove/Models${n}.lean`;
      const bounds = n === 0 ? readFileSync("test/array-bounds.lean", "utf8") : "";
      writeFileSync(file, [models, bounds, printing, ...chunks.slice(n * share, (n + 1) * share)].join("\n"));
      const { stdout } = await promisify(execFile)("elan", ["run", toolchain, "lean", file], { maxBuffer: 1e9 }).catch((error) => {
        throw new Error(error.stdout?.match(/^.*error.*$/m)?.[0] ?? error.message);
      });
      return stdout.trimEnd().split("\n");
    }),
  );
  const lines = outputs.flat();
  assert.equal(lines.length, cases.length);
  cases.forEach((c, i) => assert.equal(lines[i], c.js, c.lean));
});
