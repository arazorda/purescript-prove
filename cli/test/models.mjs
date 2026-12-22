// Compares the checker's models of JavaScript with that JavaScript, on random inputs.
// Prints a line for each difference. Takes a seed.
import { execFileSync } from "node:child_process";
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";

const packages = readdirSync(".spago/p");
const load = (name, path) =>
  import(new URL(`../../.spago/p/${packages.find((p) => p.startsWith(`${name}-`) && /^\d/.test(p.slice(name.length + 1)))}/src/${path}.js`, import.meta.url));
const [C, U, Cp, A, Sh, I, B, N] = await Promise.all([
  load("strings", "Data/String/Common"),
  load("strings", "Data/String/CodeUnits"),
  load("strings", "Data/String/CodePoints"),
  load("arrays", "Data/Array"),
  load("prelude", "Data/Show"),
  load("integers", "Data/Int"),
  load("integers", "Data/Int/Bits"),
  load("numbers", "Data/Number"),
]);

let seed=Number(process.argv[2] ?? 1); const r=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/65536)%n};
const models=readFileSync("cli/src/PursProve/Models.purs", "utf8").split('"""')[1];
const start=models.indexOf("def «PS-».model.arrayMergeInto");
const pre=models.slice(start);
const extra=[...models.slice(0,start).matchAll(/^def «PS-»\.model\.(arrayIndex|arraySlice|arrayInsertAt|arrayDeleteAt|arrayRange|showInt)[\s\S]*?(?=^(def|theorem|--|opaque|abbrev))/gm)].map(m=>m[0]).join("");
const strs=["a","b","ab","aa",",","😀","\ud83d","\ude00"," ","\n","\x01","1","\"","\\","-","+","f","9","\u3000","'","\x7f"];
const str=(m=6)=>Array.from({length:r(m)},()=>strs[r(strs.length)]).join("");
const pat=()=>Array.from({length:r(3)},()=>strs[r(4)]).join("");
const int=()=>[r(8)-4,r(100)-50,(r(65536)*65536+r(65536))|0,2147483647,-2147483648,0,-1][r(7)];
const arr=()=>Array.from({length:r(9)},()=>r(6));
const L=s=>"(["+Array.from({length:s.length},(_,i)=>s.charCodeAt(i)).join(",")+"] : List UInt16)", LA=a=>"(["+a.join(",")+"] : List Int)", n=x=>`(${x} : Int32)`;
const jS=s=>"["+Array.from({length:s.length},(_,i)=>s.charCodeAt(i)).join(", ")+"]", jA=a=>"["+a.join(", ")+"]";
const just=x=>x, no=null; const mI=x=>x===null?"none":`(some ${x})`;
const jn="(M := Option) (fun x => some x) none";
const cases=[];const add=(l,j)=>cases.push([l,j]);
const M="«PS-».model.";
for(let k=0;k<60;k++){const s=str(),p=pat(),q=str(3),i=r(12)-3,j=r(12)-4;
 add(`${M}stringIndexOf ${jn} ${L(p)} ${L(s)}`,mI(U._indexOf(just)(no)(p)(s)));
 add(`${M}stringIndexOfFrom ${jn} ${L(p)} ${n(i)} ${L(s)}`,mI(U._indexOfStartingAt(just)(no)(p)(i)(s)));
 add(`${M}stringLastIndexOf ${jn} ${L(p)} ${L(s)}`,mI(U._lastIndexOf(just)(no)(p)(s)));
 add(`${M}stringLastIndexOfFrom ${jn} ${L(p)} ${n(i)} ${L(s)}`,mI(U._lastIndexOfStartingAt(just)(no)(p)(i)(s)));
 add(`${M}stringSplit ${L(p)} ${L(s)}`,"["+C.split(p)(s).map(jS).join(", ")+"]");
 add(`${M}stringReplace ${L(p)} ${L(q)} ${L(s)}`,jS(C.replace(p)(q)(s)));
 add(`${M}stringReplaceAll ${L(p)} ${L(q)} ${L(s)}`,jS(C.replaceAll(p)(q)(s)));
 add(`${M}stringTrim ${L(s)}`,jS(C.trim(s)));
 add(`${M}stringJoin ${L(p)} [${L(s)},${L(q)},${L(p)}]`,jS(C.joinWith(p)([s,q,p])));
 add(`${M}arraySlice ${n(i)} ${n(j)} ${L(s)}`,jS(U.slice(i)(j)(s)));
 add(`${M}showString ${L(s)}`,jS(Sh.showStringImpl(s)));
 if(s.length){add(`${M}showChar ${s.charCodeAt(0)}`,jS(Sh.showCharImpl(s[0])));}
 const at0=Cp._unsafeCodePointAt0(null);
 add(`(${M}stringPoints ${L(s)}).map ${M}pointAt0`,jA(Cp._toCodePointArray(null)(at0)(s)));
 add(`${M}pointTake ${n(i)} ${L(s)}`,jS(Cp._take(null)(i)(s)));
 add(`${M}pointAt ${jn} ${M}pointAt0 ${n(i)} ${L(s)}`,mI(Cp._codePointAt(null)(just)(no)(at0)(i)(s)));
 add(`${M}pointCountPrefix ${M}pointAt0 (fun x => x < 100) ${L(s)}`,""+Cp._countPrefix(null)(at0)(x=>x<100)(s));
 const xs=arr(),m=r(5)+1,c=r(3);const f=(x,y)=>((x*m+y*c+1)%5)-2;
 add(`${M}arraySort (fun x y : Int => x * ${m} + y * ${c} + 1) (fun o => Int32.ofInt (o % 5 - 2)) ${LA(xs)}`,jA(A.sortByImpl(x=>y=>f(x,y),o=>o,xs)));
 add(`${M}arraySort (fun x y : Int => x - y) (fun o => Int32.ofInt o) ${LA(xs)}`,jA(A.sortByImpl(x=>y=>x-y,o=>o,xs)));
 add(`${M}arrayScanl (fun b (a : Int) => b * 2 - a) 1 ${LA(xs)}`,jA(A.scanlImpl(b=>a=>b*2-a,1,xs)));
 add(`${M}arrayScanr (fun (a : Int) b => b * 2 - a) 1 ${LA(xs)}`,jA(A.scanrImpl(a=>b=>b*2-a,1,xs)));
 add(`${M}arrayFindLastIndex (fun x => some x) none (fun x : Int => x < 3) ${LA(xs)}`,mI(A.findLastIndexImpl(just,no,x=>x<3,xs)));
 const a=int(),b=int(),e=r(8);
 add(`${M}quot ${n(a)} ${n(b)}`,""+(I.quot(a)(b)+0)); if(b)add(`${M}rem ${n(a)} ${n(b)}`,""+(I.rem(a)(b)+0));
 if(Math.abs(Math.pow(a,e))<=2**53)add(`${M}pow ${n(a)} ${n(e)}`,""+(I.pow(a)(e)+0));
 if(!(a<0&&(b&31)==0))add(`${M}zshr ${n(a)} ${n(b)}`,""+B.zshr(a)(b));
 add(`(${n(a)} >>> ${n(b)} : Int32)`,""+B.shr(a)(b)); add(`(${n(a)} <<< ${n(b)} : Int32)`,""+B.shl(a)(b));add(`(${n(a)} ^^^ ${n(b)} : Int32)`,""+B.xor(a)(b));
 const rad=2+r(35); add(`${M}showIntAs ${rad} ${n(a)}`,jS(I.toStringAs(rad)(a)));
 const t=["","-","+"][r(3)]+(r(2)?(a>>>0).toString(rad):str(3)); add(`${M}fromStringAs ${jn} ${rad} ${L(t)}`,mI((v=>v===null?v:v+0)(I.fromStringAsImpl(just)(no)(rad)(t))));
 const x=(r(2000)-1000)/[1,2,4,3,1e-7,1e3][r(6)]; const lx=(x<0?"(-":"(")+Math.abs(x).toExponential().replace("e+","e")+" : Float)";
 for(const [l,g] of [["numberFloor","floor"],["numberCeil","ceil"],["numberTrunc","trunc"],["numberRound","round"]]) add(`(let y := ${M}${l} ${lx}; (y == ${(v=>(v<0||Object.is(v,-0)?"(-":"(")+Math.abs(v).toExponential().replace("e+","e")+" : Float)")(N[g](x))}, decide (1.0 / y < 0.0)))`,`(true, ${1/N[g](x)<0})`);
}

// Many small definitions compile much faster than one big one or thousands of commands.
const size = 40;
const chunks = Array.from({ length: Math.ceil(cases.length / size) }, (_, k) => {
  const texts = cases.slice(k * size, (k + 1) * size).map(([lean]) => `(repr (${lean})).pretty 100000`);
  return `def c${k} (_ : Unit) : List String := [${texts.join(",\n ")}]\n#eval IO.println (String.intercalate "\\n" (c${k} ()))`;
});
mkdirSync(".purs-prove", { recursive: true });
const file = ".purs-prove/Models.lean";
writeFileSync(file, `import Lean\nset_option linter.all false\n${extra}${pre}\n${chunks.join("\n")}\n`);
let output;
try {
  output = execFileSync("elan", ["run", readFileSync("lean-toolchain", "utf8").trim(), "lean", file], { encoding: "utf8", maxBuffer: 1e9 });
} catch (e) {
  output = e.stdout;
}
const differs = (text) => ((process.exitCode = 1), console.log(text));
const lines = output.split("\n").filter(Boolean);
const plain = (text = "") => text.replace(/[()]/g, "").trim();
if (lines.length !== cases.length) differs(`Lean answered ${lines.length} of ${cases.length}: ${output.slice(0, 500)}`);
else cases.forEach(([lean, js], i) => {
  if (plain(lines[i]) !== plain(js)) differs(`${lean}: Lean ${lines[i]}, JavaScript ${js}`);
});
