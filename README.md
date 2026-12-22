# purescript-prove

Write proofs about PureScript code in PureScript, check concurrent code in every order it
can run in, and check state machines in every state they can reach.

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
    # Only for concurrent programs
    prove-aff:
      path: ../purescript-prove/aff
    # Only for state machines
    prove-machine:
      path: ../purescript-prove/machine
```

Then run this in your project:

```sh
node ../purescript-prove/bin/purs-prove.js
```

It exits with 1 if anything fails. Pass module names to check only those, and `--help`
for the options.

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

## Concurrent programs

Two programs that are each right can still get in each other's way. For those, write an
`EveryOrder`: a program in `Aff` that has to end with `true`.

```purescript
import Proof.Concurrent (EveryOrder, anyTime, everyOrder)

depositsAddUp :: EveryOrder
depositsAddUp = everyOrder do
  ref <- liftEffect (Ref.new 0)
  let
    store =
      { read: anyTime "reading" *> liftEffect (Ref.read ref)
      , write: \n -> anyTime ("writing " <> show n) *> liftEffect (Ref.write n ref)
      }
  parTraverse_ (deposit store) [ 1, 10 ]
  total <- liftEffect (Ref.read ref)
  pure (total == 11)
```

`purs-prove` runs it once for every order in which its steps can happen, and shows the
one that goes wrong:

```
FAILED  Accounts.Checks.depositsAddUp

src/Accounts/Checks.purs:11:1  Accounts.Checks.depositsAddUp
    false in this order:
      1. reading: done (1st started)
      2. reading: done (2nd started)
      3. writing 1: done
      4. writing 10: done
```

It runs your compiled code on the real `Aff`, so forks, `parallel`, cancelling, `bracket`
and `AVar` do what they do in your app. Only timers, the clock and random numbers are
replaced.

| | |
|---|---|
| `anyTime name` | Something outside that takes an unknown time, such as a request |
| `choose name [ a, b ]` | Each of these is tried: answers, failures, inputs |
| `always name condition` | Has to be true after every step from here on |

A check also fails if it gets stuck (a deadlock), if nothing catches an error, or if it
goes on forever. Timers never fire early but may fire late, so a short `delay` that starts
later can still lose to a long one.

A check is not a proof. It covers every order, but only for the inputs and the number of
fibers it has, so keep both small and use `choose`. Nine steps in three fibers have 1,680
orders, and twelve in four have 369,600. It stops at 100,000 and then counts as failed, which
`--orders` changes. See also [when there is too much to try](#when-there-is-too-much-to-try).

See [Accounts.Checks](examples/src/Accounts/Checks.purs) and
[Suggestions.Checks](examples/src/Suggestions/Checks.purs), and
[Bogus.Races](bogus/src/Bogus/Races.purs) for what goes wrong.

## State machines

A reducer can be right for each action and still get somewhere it shouldn't. An
`EveryState` tries every action in every state it can reach, for as long as there are new
ones, so it covers runs of any length:

```purescript
import Checkout (Status(..), update)
import Proof.Machine (EveryState, always, everyState, values)

checkout :: EveryState
checkout = everyState
  { start: [ { items: 0, status: Shopping } ]
  , actions: values
  , step: update
  }
  [ always "no empty orders" \cart -> cart.status /= Paid || cart.items > 0 ]
```

If that isn't so, it shows the shortest way there, and what each step changes:

```
FAILED  Checkout.Checks.checkout

src/Checkout/Checks.purs:8:1  Checkout.Checks.checkout
    "no empty orders" doesn't hold after these steps:
         { items: 0, status: Shopping }
      1. Pay
         status: Paying
      2. (Answered true)
         status: Paid
```

States need `Ord` and `Show`, and actions need `Show`. States that are equal count as one.
An action that isn't possible returns the state as it was.

| Rules | |
|---|---|
| `always name p` | True in every state |
| `eachStep name p` | True for every state, action and next state |
| `follows name design f` | Does nothing that a simpler machine doesn't allow. See below |
| `stopsOnlyWhen name p` | True wherever no action is possible, so it never gets stuck elsewhere |
| `canReach name p` | True in some state. Shows that the check gets to what it is about |
| `eventually name p` | Becomes true, whatever happens |
| `leadsTo name p q` | Whenever `p` is true, `q` is then or later |
| `againAndAgain name p` | Always becomes true again |
| `settles name p` | Stays true from some point on |

| Settings | |
|---|---|
| `fair actions` | One of these happens at some point, if from then on one is always possible |
| `stronglyFair actions` | The same if one is possible again and again |
| `onlyWhile p` | Doesn't go on from states where this is false |

- **`values` lists every action.** It takes the numbers from -3 to 3, the strings `""`,
  `"a"` and `"b"`, and arrays of at most two elements. `valuesFrom small { ints = [ 0, 100 ] }`
  takes others, and you can always write the list yourself. Your types need `Generic`.
- **Nothing has to happen unless you say so.** Users leave and servers go down. So
  `eventually` fails until `fair` says what does go on by itself.
- **What is outside has to be in the state too**, such as requests that are under way.
  [Checkout.Checks](examples/src/Checkout/Checks.purs) puts a bank around the real `update`.
- **A design is a second, smaller machine.** `follows "a countdown" countdown jobsLeft` says
  that a job queue is a number that goes down one by one: `jobsLeft` turns each state into
  one of the design's, and each step has to be one the design can take, or leave its state
  as it is. This says what may happen, not that it does, so add an `eventually` for that.
- **It has to have an end of states.** It stops at a million and then counts as failed,
  which `--states` changes. For a machine that counts on forever, use `onlyWhile`. See also
  [when there is too much to try](#when-there-is-too-much-to-try).

A check isn't a proof here either: it covers every state, but only for the actions and
starts it was given. For all of them, prove that each step keeps a rule true. See also
[Jobs.Checks](examples/src/Jobs/Checks.purs), and
[Bogus.Machines](bogus/src/Bogus/Machines.purs) for what goes wrong.

## When there is too much to try

With `--samples 1000`, a check that has too many orders or states to try them all goes on
with 1,000 random runs. If nothing goes wrong, it doesn't fail:

```
SAMPLED Bogus.Large.manyButFine (100000 orders and 1000 random runs)
```

This finds bugs that take many steps to get to, and leaves out the steps that don't matter
before it shows them. But it says nothing about what it hasn't tried, so make checks small
enough for `CHECKED` where you can. The runs are the same each time, unless you change
`--seed`. For a machine, each goes on for up to 100 steps.

## What works

- Data types, newtypes, records (open ones too), and types defined in terms of each other
- Pattern matching with guards, type classes and their instances
- Recursion, also between functions, in local functions, and on an `Int`
- Private functions and types, without exporting them
- `Int`, `Number`, `Boolean`, `String`, `Char` and `Array`
- Library code, checked from its own source: `Maybe`, `Either`, `Tuple`, `Data.List`,
  `Data.Map`, `State`, `Reader`, `Writer`, `Except`
- `==`, `compare` and `show` on records
- Most of `Data.Array`, `Data.String`, `Data.Int` and `Data.Number`, including `sort`
- `Effect` and `Aff` programs with exceptions, and functions written in JavaScript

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

About an `Effect` or an `Aff`, you can prove which effects run, in what order, and what
happens to exceptions, but not what the effects do. `retry 3 (pure a) === pure a` can be
proved, but not that a `Ref` holds what was written to it. A theorem sees one fiber.
Forks, `parallel` and cancelling are for checks.

## What doesn't

A theorem that reaches one of these fails and says why:

- Recursion that can't be seen to end, unless the recursive call is the last thing the
  function does (see above)
- Types that contain functions from themselves, such as `newtype F = F (F -> Int)`
- `unsafeCoerce`, and other foreign functions that promise a value of any type
- `ST`, and functions with a `Partial` constraint, except in the library functions above

These work, but little can be proved about them, because only their type is known:
`toUpper`, `toLower`, `localeCompare`, regular expressions, and `show` on a `Number`.

## What you trust

- The translation, in [cli/src/PursProve](cli/src/PursProve), and its models of
  library functions written in JavaScript, in [Lean.purs](cli/src/PursProve/Lean.purs) and
  [Models.purs](cli/src/PursProve/Models.purs). The tests compare them with the
  JavaScript, mostly on random inputs
- For checks, that [explore](explore) tries every order and every state. The tests compare
  it with simulated event loops, and with a simpler search on random machines
- That foreign functions have the type they claim, and are pure unless they are effects.
  An `Error` that isn't a JavaScript error breaks this
- The PureScript compiler, and Lean's checker
- That the program has enough stack and memory

## Development

```sh
npm test        # examples pass, bogus ones fail, and the models agree with JavaScript
npm run prove   # run the examples
npm run format
```
