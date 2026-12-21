# purescript-prove

Write proofs about PureScript code in PureScript.

```purescript
module Lists.Proofs where

import Lists (List(..), append)
import Proof (Theorem, by, qed, theorem, (===))

appendNil :: forall a. List a -> Theorem
appendNil xs = theorem (append xs Nil === xs) case xs of
  Nil -> qed
  Cons _ rest -> by [ appendNil rest ]
```

`purs-prove` compiles your project, translates the theorems and the code they
mention from the compiler's own output, and has [Lean](https://lean-lang.org)
check them. There is no second copy of the code, so nothing can drift. You never
write Lean, and errors point at your `.purs` files:

```
FAILED  Lists.Proofs.appendNil

src/Lists/Proofs.purs:9:18  Lists.Proofs.appendNil
    not proved. What is left to show:
    ⊢ rest = Cons a✝ rest
```

## Setup

You need `purs`, `spago` and [`elan`](https://lean-lang.org/install), which installs
the right Lean by itself.

This isn't published yet, so build a checkout and point your project at it:

```sh
npm install && npm run build
```

```yaml
# spago.yaml
workspace:
  extraPackages:
    prove:
      path: ../purescript-prove/lib
```

Then run this in your project:

```sh
node ../purescript-prove/bin/purs-prove.js
```

It exits with 1 if any theorem isn't proved. Pass module names to check only those,
and `--help` for the options.

## Writing theorems

A theorem is a function. Its arguments are what it holds for, so it is proved for
every value of them.

| Laws | |
|---|---|
| `a === b` | Both sides are always equal |
| `holds b` | A `Boolean` is always `true` |
| `p ==> q` | Whenever `p` holds, so does `q` |

| Proofs | |
|---|---|
| `qed` | Follows from the definitions |
| `by [ lemma x, ... ]` | Follows from these theorems |
| `case x of ...` | One proof per case |

A theorem that uses itself on a smaller part of an argument is a proof by induction.
An `Int` that counts towards a bound also gets smaller:

```purescript
evensIsIdentity :: Int -> Theorem
evensIsIdentity n = theorem (evens n === n) case n == 0 of
  true -> qed
  false -> by [ evensIsIdentity (n - 1) ]
```

- **Keep theorems in their own modules** (`Order.Proofs` for `Order`). Your app never
  imports them, so they stay out of the bundle.
- **To prove something about a local loop, copy the loop.** A theorem can't name the `go`
  inside `reverse`. Write the same loop in the proof module, show that `reverse` equals
  it with `qed`, and prove the rest about the copy. If they ever differ, that `qed` fails.
  See [Loops.Proofs](examples/src/Loops/Proofs.purs).
- **A law can be too weak.** An `append` that drops elements is still associative.

See [examples](examples/src) for more, and [bogus](bogus/src/Bogus) for what gets
rejected.

## What works

- Data types, newtypes, records (open ones too), and types defined in terms of each other
- Pattern matching with guards, type classes and their instances
- Recursion, also between functions, in local functions, and on an `Int`
- Private functions and types, without exporting them
- `Int`, `Number`, `Boolean`, `String`, `Char` and `Array`
- Library code, checked from its own source: `Maybe`, `Either`, `Tuple`, `Data.List`,
  `Data.Map`, `State`, `Reader`, `Writer`, `Except`
- `Effect` and `Aff` programs, and functions written in JavaScript

`Int` and `Number` behave as they do in JavaScript. `n + 1 > n` is rejected because `Int`
wraps at 32 bits, and `x == x` is rejected for a `Number` because of `NaN`.

Nothing is known about a function written in JavaScript, except that it returns the same
result for the same arguments. The checker lists the ones it took that on trust for:

```
Taken to be pure functions, because they are foreign: Effect.Console.log, Programs.checksum
```

A function whose recursive call is the last thing it does is accepted even if nobody knows
that it ends. Proofs about it then mean "if this finishes, the result is right", and the
checker lists it:

```
May run forever for some arguments, and the proofs only cover the others: Sorting.collatz
```

About an `Effect`, you can prove which effects run and in what order, but not what they do.
About an `Aff`, you can prove little, because its operations are all JavaScript.

## What doesn't

A theorem that reaches one of these fails and says why:

- Recursion that can't be seen to end, unless the recursive call is the last thing the
  function does (see below)
- Types that contain functions from themselves, such as `newtype F = F (F -> Int)`
- `unsafeCoerce`, and other foreign functions that promise a value of any type

Laws about `Data.Array.sort` and most of `Data.String` usually can't be proved, because
those are JavaScript.

## What you trust

- The translation, in [cli/src/PursProve](cli/src/PursProve), and its models of
  Prelude's foreign functions, in [Lean.purs](cli/src/PursProve/Lean.purs)
- That foreign functions have the type they claim, and are pure unless they are effects
- The PureScript compiler, and Lean's checker
- That the program has enough stack and memory

## Development

```sh
npm test        # examples pass, bogus theorems fail, and Lean's results agree with JavaScript
npm run prove   # check the examples
npm run format
```
