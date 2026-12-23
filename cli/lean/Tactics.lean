-- Commands and terms

open Lean Meta Elab Command Term Tactic

def js.isOurs (name : Name) : Bool := name.getRoot == `«PS-»

-- Keeps the first of its parts that Lean accepts. It stops early at an error that isn't
-- about whether a recursion ends.
declare_syntax_cat ps_part
syntax "ps_or " command* : ps_part
elab "ps_first " parts:ps_part* "ps_end" : command => do
  let before ← get
  for part in parts do
    let `(ps_part| ps_or $cs*) := part | throwUnsupportedSyntax
    set { before with messages := {} }
    cs.forM elabCommand
    let errors ← (← get).messages.toList.filterMapM fun m => do if m.severity == .error then return some (← m.data.toString) else return none
    unless errors.any fun e => ["terminat", "recursion", "monotone"].any fun word => (e.splitOn word).length > 1 do break
  modify fun after => { after with messages := before.messages ++ after.messages }

-- Declares that a type has a value, if that can be seen.
elab "ps_nonempty " names:ident* : command => do
  let before ← get
  let names : Array Term := names.map (⟨·.raw⟩)
  elabCommand (← `(deriving instance Nonempty for $names,*))
  if (← get).messages.hasErrors then set before

-- Writes out what is marked with `inline`, and picks a type wherever one was left open.
-- PureScript only allows that where it makes no difference.
syntax (name := js.any) "ps_any% " term : term
@[term_elab js.any] def js.elabAny : TermElab := fun stx expected => do
  let e ← elabTermEnsuringType stx[1] expected
  synthesizeSyntheticMVarsNoPostponing
  for m in ← getMVars e do
    unless ← m.isAssigned do
      forallTelescopeReducing (← m.getType) fun xs t => do
        if t.isSort then m.assign (← mkLambdaFVars xs (mkConst ``Unit))
  let env ← getEnv
  -- Lean marks the functions it makes for matches as well.
  Core.betaReduce (← deltaExpand (← instantiateMVars e) fun n => js.isOurs n && Compiler.hasInlineAttribute env n && !isMatcherCore env n)

-- A class member of the given instance. The instance says which types are meant, where the
-- expected type could show a newtype instead of what's in it.
elab "ps_member% " d:term:max label:ident : term => do
  let dict ← instantiateMVars (← elabTerm d none)
  let member ← mkProjection dict label.getId
  -- Writes out one that only calls something else.
  let field ← match ← unfoldDefinition? dict with
    | some known => whnfCore ((← unfoldDefinition? (← mkProjection known label.getId)).getD member)
    | none => pure member
  let isCall ← match field.getLambdaBody.getAppFn with
    | .const name _ => pure (name != ``ite && !(← isMatcher name))
    | _ => pure false
  return (← elabAppArgs (if isCall then field else member) #[] #[] none false false).headBeta

-- Tactics

-- Some value of a type, for a function from JavaScript.
macro "ps_some" : tactic => `(tactic| first
  | exact Classical.ofNonempty
  | (intros; first | assumption | exact Classical.ofNonempty)
  | fail "This is foreign code, and its type promises more than can be taken on trust")

-- Closes an equation without variables by computing both sides.
elab "ps_same" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let some (_, a, b) := goal.eq? | throwError "not an equation"
  if goal.hasFVar || goal.hasMVar then throwError "not closed"
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) {} a b) do throwError "not the same"
  closeMainGoal `ps_same (← mkEqRefl a)

elab "ps_closed" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if goal.hasFVar || goal.hasMVar then throwError "not closed"

-- Unlike `first`, this survives running out of steps.
elab "ps_quietly " t:tacticSeq : tactic => do
  let before ← saveState
  tryCatchRuntimeEx (Core.withCurrHeartbeats (evalTactic t)) fun _ => do
    before.restore
    throwError "failed"

-- Lean keeps recursion on anything but a part of an argument from being written out.
def js.isLoop (name : Name) : MetaM Bool := return js.isOurs name && (← getReducibilityStatus name) == .irreducible

private def js.wasLocal : Name → Bool | .str _ s => s.contains '.' | _ => false

private partial def js.goalMentions (pred : Name → MetaM Bool) : TacticM Bool := withMainContext do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut queue : List Name := (← instantiateMVars (← getMainTarget)).getUsedConstants.toList
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      queue := (← instantiateMVars decl.type).getUsedConstants.toList ++ queue
  while !queue.isEmpty do
    match queue with
    | [] => break
    | name :: rest =>
      queue := rest
      if visited.contains name then continue
      visited := visited.insert name
      if ← pred name then return true
      if js.isOurs name then
        if let some info := env.find? name then
          if let some val := info.value? then
            for next in val.getUsedConstants do
              if !visited.contains next then
                queue := next :: queue
  return false

elab "ps_has_loop" : tactic => do
  unless ← js.goalMentions (fun n => do
      if !(js.isOurs n) then return false
      if !(js.wasLocal n || (← js.isLoop n)) then return false
      return (← getFunIndInfo? (cases := false) (unfolding := false) n).isSome) do
    throwError "no loop"

elab "ps_has_irred_loop" : tactic => do
  unless ← js.goalMentions js.isLoop do
    throwError "no loop"

elab "ps_has_effect" : tactic => do
  unless ← js.goalMentions fun n =>
      return n == ``js.bind || n == ``js.catch || n == ``js.handle || n == ``Effect.Aff._liftEffect do
    throwError "no effect"

elab "ps_has_div_mul" : tactic => do
  unless ← js.goalMentions fun n =>
      return n == ``Data.EuclideanRing.intDiv || n == ``Data.EuclideanRing.intMod || n == ``Data.Semiring.intMul do
    throwError "no div/mul"

-- What writes out the loops in an expression, and the loops in those.
partial def js.loops (found : Array Name) (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  e.getUsedConstants.foldlM (init := found) fun found name => do
    let plain := name.str "$plain"
    if found.contains name || found.contains plain || !(← js.isLoop name) then return found
    match env.find? plain with
      | some info => js.loops (found.push plain) info.type
      | none => return found.push name

-- Writes out the loops in the goal, over and over.
elab "ps_unfold" : tactic => withMainContext do
  let loops ← js.loops #[] (← instantiateMVars (← getMainTarget))
  if loops.isEmpty then throwError "no loop in the goal"
  let lemmas ← loops.mapM fun name => `(Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ name)):ident)
  evalTactic (← `(tactic| simp [$lemmas,*]))

-- Try one equation before normalizing both recursive calls. This also works
-- for a partial function with a symbolic accumulator.
elab "ps_step" : tactic => withMainContext do
  let loops ← js.loops #[] (← instantiateMVars (← getMainTarget))
  let some name := loops[0]? | throwError "no loop in the goal"
  evalTactic (← `(tactic| rw [$(mkIdent (`_root_ ++ name)):ident] <;> rfl))

-- Finds a loop in the goal, or a function that was local, and does an induction that
-- follows its recursion. What it starts with (`go Nil xs`) is replaced by anything first,
-- because it changes on the way.
elab "ps_loop" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let wasLocal : Name → Bool | .str _ s => s.contains '.' | _ => false
  let names ← goal.getUsedConstants.filterM fun n => return js.isOurs n && (wasLocal n || (← js.isLoop n))
  let some call := goal.find? fun e => !e.hasLooseBVars && e.getAppNumArgs > 0 && names.contains (e.getAppFn.constName?.getD .anonymous)
    | throwError "no loop in the goal"
  let name := call.getAppFn.constName!
  let some info ← getFunIndInfo? (cases := false) (unfolding := false) name | throwError "no induction for the loop"
  let given := call.getAppArgs
  let explicit := (← getFunInfo call.getAppFn).paramInfo.map (·.isExplicit)
  let mut g ← getMainGoal
  let mut args : Array Term := #[]
  for i in [0:given.size] do
    if info.params[i]?.any (· matches .target) && !given[i]!.isFVar then
      let x := Name.mkSimple s!"loop{i}"
      let (_, g') ← g.generalize #[{ expr := given[i]!, xName? := some x }]
      g := g'
      args := args.push (mkIdent x)
    else if explicit[i]?.getD true then
      args := args.push (← g.withContext (PrettyPrinter.delab given[i]!))
  replaceMainGoal [g]
  evalTactic (← `(tactic| fun_induction $(mkIdent (`_root_ ++ name)) $args*))

-- Writes out loops for as long as there are any. A hundred rounds take a few percent of the
-- steps that it gets, so what runs out of them most likely goes on forever.
elab "ps_compute" : tactic => do
  let before ← saveState
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats do
      withTheReader Core.Context (fun context => { context with maxHeartbeats := context.maxHeartbeats / 4 }) do
        evalTactic (← `(tactic| (try simp_all); (repeat ps_unfold); first | done | ps_same | grind)))
    fun _ => do
      before.restore
      throwError "failed"

-- Splits small bounded `Int` / `Char` ranges and finite equality disjunctions automatically.
def js.int32_cases (lo : Int) : Nat → (Int32 → Prop) → Prop
  | 0, _ => True
  | n + 1, P => P (Int32.ofInt lo) ∧ js.int32_cases (lo + 1) n P

theorem js.int32_by_cases (x : Int32) (lo : Int) (n : Nat)
    (hlo : lo ≤ x.toInt) (hhi : x.toInt < lo + n)
    {P : Int32 → Prop} (hall : js.int32_cases lo n P) : P x := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rcases hall with ⟨h0, hrest⟩
    by_cases h : x.toInt = lo
    · have heq : x = Int32.ofInt lo := by
        apply Int32.toInt_inj.mp
        have := Int32.le_toInt x
        have := Int32.toInt_lt x
        rw [Int32.toInt_ofInt_of_le] <;> omega
      rwa [heq]
    · exact ih (lo + 1) (by omega) (by omega) hrest

def js.uint16_cases (lo : Nat) : Nat → (UInt16 → Prop) → Prop
  | 0, _ => True
  | n + 1, P => P (UInt16.ofNat lo) ∧ js.uint16_cases (lo + 1) n P

theorem js.uint16_by_cases (x : UInt16) (lo n : Nat)
    (hlo : lo ≤ x.toNat) (hhi : x.toNat < lo + n)
    {P : UInt16 → Prop} (hall : js.uint16_cases lo n P) : P x := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rcases hall with ⟨h0, hrest⟩
    by_cases h : x.toNat = lo
    · have heq : x = UInt16.ofNat lo := by rw [← h, UInt16.ofNat_toNat]
      rwa [heq]
    · exact ih (lo + 1) (by omega) (by omega) hrest

section Bounded
open Lean Meta Elab Tactic

private def maxBoundedCases : Nat := 64

private def parseInt32Lit (e : Expr) : MetaM (Option Int) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let toInt ← mkAppM ``Int32.toInt #[e]
    let reduced ← withTransparency .all (whnf toInt)
    if reduced.isAppOfArity ``Int.ofNat 1 then
      let arg ← withTransparency .all (whnf (reduced.getArg! 0))
      if let some n := arg.rawNatLit? then return some (Int.ofNat n)
    if reduced.isAppOfArity ``Int.negSucc 1 then
      let arg ← withTransparency .all (whnf (reduced.getArg! 0))
      if let some n := arg.rawNatLit? then return some (Int.negSucc n)
    return none
  catch _ => return none

private def parseUInt16Lit (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  try
    let toNat ← mkAppM ``UInt16.toNat #[e]
    let reduced ← withTransparency .all (whnf toNat)
    return reduced.rawNatLit?
  catch _ => return none

private def updateBound (m : Std.HashMap FVarId (Option Int × Option Int)) (v : FVarId)
    (lo? hi? : Option Int) : Std.HashMap FVarId (Option Int × Option Int) :=
  let (oldLo, oldHi) := m.getD v (none, none)
  let newLo := match oldLo, lo? with
    | some a, some b => some (max a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  let newHi := match oldHi, hi? with
    | some a, some b => some (min a b)
    | some a, none => some a
    | none, some b => some b
    | none, none => none
  m.insert v (newLo, newHi)

private def extractBound (parseLit : Expr → MetaM (Option Int)) (tyName : Name) (prop : Expr)
    (m : Std.HashMap FVarId (Option Int × Option Int)) : MetaM (Std.HashMap FVarId (Option Int × Option Int)) := do
  let prop ← whnfR prop
  let isTy (e : Expr) : MetaM Bool := do
    return (← whnfR (← inferType e)).isConstOf tyName
  let addRel (op : Name) (lhs rhs : Expr) (neg : Bool) : MetaM (Std.HashMap FVarId (Option Int × Option Int)) := do
    let (isLt, a, b) ← match op with
      | ``LT.lt => pure (if neg then (false, rhs, lhs) else (true, lhs, rhs))
      | ``LE.le => pure (if neg then (true, rhs, lhs) else (false, lhs, rhs))
      | ``GT.gt => pure (if neg then (false, lhs, rhs) else (true, rhs, lhs))
      | ``GE.ge => pure (if neg then (true, lhs, rhs) else (false, rhs, lhs))
      | _ => return m
    let a ← whnfR a
    let b ← whnfR b
    if a.isFVar && (← isTy a) then
      if let some k ← parseLit b then
        return updateBound m a.fvarId! none (some (if isLt then k - 1 else k))
    if b.isFVar && (← isTy b) then
      if let some k ← parseLit a then
        return updateBound m b.fvarId! (some (if isLt then k + 1 else k)) none
    return m
  if prop.isAppOfArity ``Not 1 then
    let inner ← whnfR (prop.getArg! 0)
    if inner.getAppNumArgs == 4 then
      let fn := inner.getAppFn.constName?.getD .anonymous
      return ← addRel fn (inner.getArg! 2) (inner.getArg! 3) true
    return m
  if prop.isAppOfArity ``Eq 3 then
    let a ← whnfR (prop.getArg! 1)
    let b ← whnfR (prop.getArg! 2)
    if a.isFVar && (← isTy a) then
      if let some k ← parseLit b then return updateBound m a.fvarId! (some k) (some k)
    if b.isFVar && (← isTy b) then
      if let some k ← parseLit a then return updateBound m b.fvarId! (some k) (some k)
    return m
  if prop.getAppNumArgs == 4 then
    let fn := prop.getAppFn.constName?.getD .anonymous
    return ← addRel fn (prop.getArg! 2) (prop.getArg! 3) false
  return m

private partial def collectConjuncts (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then
    let acc ← collectConjuncts (e.getArg! 0) acc
    collectConjuncts (e.getArg! 1) acc
  else
    return acc.push e

private partial def finiteOrCost (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  if e.isAppOfArity ``Or 2 then
    let some l ← finiteOrCost (e.getArg! 0) | return none
    let some r ← finiteOrCost (e.getArg! 1) | return none
    return some (l + r)
  if e.isAppOfArity ``And 2 then
    let parts ← collectConjuncts e
    let mut im : Std.HashMap FVarId (Option Int × Option Int) := {}
    let mut cm : Std.HashMap FVarId (Option Int × Option Int) := {}
    for p in parts do
      im ← extractBound parseInt32Lit ``Int32 p im
      cm ← extractBound (fun x => return (← parseUInt16Lit x).map Int.ofNat) ``UInt16 p cm
    let mut best : Option Nat := none
    for (_, (lo?, hi?)) in im.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo (-2147483648)
        let hi' := min hi 2147483647
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ maxBoundedCases && (best.isNone || cnt < best.get!) then best := some (max cnt 1)
    for (_, (lo?, hi?)) in cm.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo 0
        let hi' := min hi 65535
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ maxBoundedCases && (best.isNone || cnt < best.get!) then best := some (max cnt 1)
    return best
  if e.isAppOfArity ``Eq 3 then
    let a ← whnfR (e.getArg! 1)
    let b ← whnfR (e.getArg! 2)
    if a.isFVar && !b.hasFVar then return some 1
    if b.isFVar && !a.hasFVar then return some 1
  return none

private def closeLeaf : TacticM Unit := do
  evalTactic (← `(tactic| first
    | ps_same
    | grind
    | decide +kernel
    | (simp_all <;> grind)
    | ps_compute))

private partial def splitBounded (budgetRef : IO.Ref Nat) : TacticM Unit := do
  if (← budgetRef.get) == 0 then throwError "bounded case budget exceeded"
  try evalTactic (← `(tactic| simp only [
    ge_iff_le, gt_iff_lt, JSInt.word_lt, JSInt.word_le, JSInt.neg, JSInt.bits_word,
    Proof.implies, Proof.holds, Proof.equals,
    Data.HeytingAlgebra.boolConj, Data.HeytingAlgebra.boolDisj, Data.HeytingAlgebra.boolNot,
    Data.Eq.eqIntImpl, Data.Eq.eqCharImpl, Data.Eq.eqBooleanImpl, Data.Eq.eqStringImpl,
    Data.Eq.«notEq.Data.Eq.eqInt», Data.Eq.«notEq.Data.Eq.eqChar»,
    Data.Ord.«lessThan.Data.Ord.ordInt», Data.Ord.«lessThanOrEq.Data.Ord.ordInt»,
    Data.Ord.«greaterThan.Data.Ord.ordInt», Data.Ord.«greaterThanOrEq.Data.Ord.ordInt»,
    Data.Ord.«lessThan.Data.Ord.ordChar», Data.Ord.«lessThanOrEq.Data.Ord.ordChar»,
    Data.Ord.«greaterThan.Data.Ord.ordChar», Data.Ord.«greaterThanOrEq.Data.Ord.ordChar»,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not] at *)) catch _ => pure ()
  try evalTactic (← `(tactic| repeat intro)) catch _ => pure ()
  let mut splitAnd := true
  while splitAnd do
    splitAnd := false
    let found? ← withMainContext do
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if (← whnfR decl.type).isAppOfArity ``And 2 then
          return some decl.fvarId
      return none
    if let some fv := found? then
      let g ← getMainGoal
      let #[sg] ← g.cases fv | throwError "expected single And subgoal"
      setGoals [sg.mvarId]
      splitAnd := true
  let remaining ← budgetRef.get
  let bestOr ← withMainContext do
    let mut best : Option (FVarId × Nat) := none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      if (← whnfR decl.type).isAppOfArity ``Or 2 then
        if let some cost ← finiteOrCost decl.type then
          if cost ≤ remaining && (best.isNone || cost < best.get!.2) then
            best := some (decl.fvarId, cost)
    return best
  if let some (fvarId, _) := bestOr then
    let g ← getMainGoal
    let subgoals ← g.cases fvarId
    for sg in subgoals do
      setGoals [sg.mvarId]
      let rem ← budgetRef.get
      if rem == 0 then throwError "bounded case budget exceeded"
      try
        closeLeaf
        budgetRef.modify (· - 1)
      catch _ =>
        splitBounded budgetRef
    setGoals []
    return
  let best ← withMainContext do
    let mut intBounds : Std.HashMap FVarId (Option Int × Option Int) := {}
    let mut charBounds : Std.HashMap FVarId (Option Int × Option Int) := {}
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← whnfR decl.type
      if ty.isConstOf ``UInt16 then
        charBounds := updateBound charBounds decl.fvarId (some 0) none
      intBounds ← extractBound parseInt32Lit ``Int32 decl.type intBounds
      charBounds ← extractBound (fun e => return (← parseUInt16Lit e).map Int.ofNat) ``UInt16 decl.type charBounds
    let mut res : Option (Bool × FVarId × Int × Nat) := none
    for (fv, (lo?, hi?)) in intBounds.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo (-2147483648)
        let hi' := min hi 2147483647
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ remaining && (res.isNone || cnt < res.get!.2.2.2) then
          res := some (false, fv, lo', cnt)
    for (fv, (lo?, hi?)) in charBounds.toList do
      if let (some lo, some hi) := (lo?, hi?) then
        let lo' := max lo 0
        let hi' := min hi 65535
        let cnt := if hi' < lo' then 0 else (hi' - lo' + 1).toNat
        if cnt ≤ remaining && (res.isNone || cnt < res.get!.2.2.2) then
          res := some (true, fv, lo', cnt)
    return res
  let some (isChar, fv, lo, cnt) := best | throwError "no small bounded integer variable"
  let gAll ← withMainContext do
    let xExpr := mkFVar fv
    let g ← getMainGoal
    let proveAux (prop : Expr) : TacticM Expr := do
      let m ← mkFreshExprMVar prop
      let saved ← getGoals
      setGoals [m.mvarId!]
      try
        evalTactic (← `(tactic| first | grind | omega | (simp_all <;> omega)))
        if !(← getGoals).isEmpty then throwError "aux not closed"
      finally
        setGoals saved
      instantiateMVars m
    let (lemmaName, loExpr, hloProof, hhiProof) ← if !isChar then do
      let loExpr := toExpr lo
      let nExpr := toExpr cnt
      let xToInt ← mkAppM ``Int32.toInt #[xExpr]
      let hloProp ← mkAppM ``LE.le #[loExpr, xToInt]
      let hiBound ← mkAppM ``HAdd.hAdd #[loExpr, ← mkAppM ``Int.ofNat #[nExpr]]
      let hhiProp ← mkAppM ``LT.lt #[xToInt, hiBound]
      pure (``js.int32_by_cases, loExpr, ← proveAux hloProp, ← proveAux hhiProp)
    else do
      let loNat := lo.toNat
      let loExpr := toExpr loNat
      let nExpr := toExpr cnt
      let xToNat ← mkAppM ``UInt16.toNat #[xExpr]
      let hloProp ← mkAppM ``LE.le #[loExpr, xToNat]
      let hiBound ← mkAppM ``HAdd.hAdd #[loExpr, nExpr]
      let hhiProp ← mkAppM ``LT.lt #[xToNat, hiBound]
      pure (``js.uint16_by_cases, loExpr, ← proveAux hloProp, ← proveAux hhiProp)
    let depHyps := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.fvarId != fv && !d.isImplementationDetail && d.type.containsFVar fv then acc.push d.fvarId else acc
    let (_, g1) ← g.revert depHyps (preserveOrder := true)
    g1.withContext do
      let target ← g1.getType
      let P ← mkLambdaFVars #[xExpr] target
      let casesFn := if !isChar then ``js.int32_cases else ``js.uint16_cases
      let casesProp ← mkAppM casesFn #[loExpr, toExpr cnt, P]
      let mAll ← mkFreshExprMVar casesProp
      let proof ← mkAppOptM lemmaName #[some xExpr, some loExpr, some (toExpr cnt), some hloProof, some hhiProof, some P, some mAll]
      g1.assign proof
      return mAll.mvarId!
  let mut cur := gAll
  for _ in [0:cnt] do
    setGoals [cur]
    let [gHead, gTail] ← cur.applyConst ``And.intro | throwError "expected conjunction"
    setGoals [gHead]
    let rem ← budgetRef.get
    if rem == 0 then throwError "bounded case budget exceeded"
    try
      closeLeaf
      budgetRef.modify (· - 1)
    catch _ =>
      splitBounded budgetRef
    cur := gTail
  setGoals [cur]
  let _ ← cur.applyConst ``True.intro
  setGoals []

elab "ps_bounded" : tactic => do
  let before ← saveState
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := ctx.maxHeartbeats / 4 }) do
        let budgetRef ← IO.mkRef maxBoundedCases
        splitBounded budgetRef)
    fun _ => do
      before.restore
      throwError "failed"
-- Only enumerate signed words after separately proving both exceptional cases.
elab "ps_split_int" : tactic => withMainContext do
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && decl.type.isConstOf ``JSInt then
      let goals ← (← getMainGoal).cases decl.fvarId
      replaceMainGoal (goals.toList.map (·.mvarId))
      return
  throwError "no integer to split"
end Bounded

-- Reduce length and lookup algebraically before kernel evaluation. Even a
-- closed expression may describe a replicated array with billions of cells.
elab "ps_array_sizes" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  let names := goal.getUsedConstants
  if names.contains ``Data.Array.replicate &&
      (names.contains ``Data.Array.length || names.contains ``Data.Array.index) then
    evalTactic (← `(tactic| simp only [Data.Array.length, Data.Array.index,
      Data.Array.replicate, List.length_replicate, List.length_append, List.getElem?_replicate]))

-- Lean's automation, from the quickest to the most thorough. When none of it works, the
-- last steps leave the simplified goal behind for the error message.
macro "ps_close" : tactic => `(tactic| (try ps_array_sizes) <;> first
  | ps_same
  | (ps_closed; ps_compute)
  | ps_quietly ps_step
  | grind
  | decide +kernel
  | ps_quietly (ps_has_loop; (try simp); ps_loop <;> grind)
  | ps_quietly (
      simp_all [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, - Data.Semiring.intMul, ← Int32.toInt_inj, js.mul_eq_word, js.word_eq_mul, js.mul_eq_mul] <;>
      intros <;>
      first
        | grind
        | grind (ring := false) [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, - Data.Semiring.intMul, - JSInt.bits_congr, Int32.toInt_add, Int32.toInt_sub, Int32.toInt_neg, Int32.toInt_inj, js.bmod_id, js.mul_toInt, js.mod_toInt_all]
        | grind [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, - Data.Semiring.intMul, js.div_toInt, js.mod_toInt_all, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le, Int32.toInt_add, Int32.toInt_sub, Int32.toInt_mul, Int.bmod])
  | ps_quietly (grind [Int32.toInt_add, Int32.toInt_sub, Int.bmod])
  | ps_quietly (ps_has_div_mul; simp_all <;> grind)
  | ((fail_if_success ps_closed); ps_has_irred_loop; ps_compute)
  | ps_quietly (ps_has_effect; simp_all [js.bind_handle, js.catch_handle, js.pure_handle, js.throw_handle, js.handle_same, js.handle_unit, js.handle_handle]; done)
  | ps_quietly (grind [- Data.EuclideanRing.intDiv, - Data.EuclideanRing.intMod, js.div_toInt, js.mod_toInt, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le])
  | ps_quietly (ps_split_int <;> first | ps_same | (intros; ps_same) | decide +kernel | grind | (ps_closed; ps_has_irred_loop; ps_compute) | ((fail_if_success ps_closed); first | ps_bounded | (simp [-JSInt.le, -JSInt.lt, ge_iff_le, gt_iff_lt, JSInt.word_le, JSInt.word_lt]; ps_bounded) | (simp_all <;> grind) | (ps_has_irred_loop; ps_compute)))
  | ps_quietly ps_bounded
  | simp_all
  | skip)

-- A match is the same without remembering what it looked at.
macro "ps_plain" : tactic => `(tactic| ((repeat' first | split | (congr 1; funext _)); all_goals (first | (with_reducible rfl) | grind only | grind)))

-- Counting is seen as unsigned, because it comes round to its end from the other side when
-- it wraps.
theorem js.toUInt32_toNat (q : Int32) : (q.toUInt32.toNat : Int) = q.toInt % 4294967296 := by
  have h : q.toInt = q.toBitVec.toInt := rfl
  have h2 : q.toUInt32.toNat = q.toBitVec.toNat := rfl
  rw [h, h2, BitVec.toInt_eq_toNat_bmod]
  have := q.toBitVec.isLt
  simp only [Int.bmod]; omega
theorem js.toUInt32_lt (p q : Int32) : (p.toUInt32.toNat < q.toUInt32.toNat) ↔ p.toInt % 4294967296 < q.toInt % 4294967296 := by
  rw [← js.toUInt32_toNat, ← js.toUInt32_toNat]; omega

section Termination
open Lean Meta Elab Tactic

private def isUsedName (n : Name) : Bool :=
  let chars := n.toString.toList
  chars.take 4 == ['u', 's', 'e', 'd'] &&
    let rest := chars.drop 4
    !rest.isEmpty && rest.all Char.isDigit

elab "ps_clear_used" : tactic => do
  let mut g ← getMainGoal
  let toClear ← g.withContext do
    let lctx ← getLCtx
    let mut ids : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if isUsedName decl.userName then
        if ← isProp decl.type then
          ids := ids.push decl.fvarId
    return ids.reverse
  for fv in toClear do
    g ← g.tryClear fv
  replaceMainGoal [g]

elab "ps_clear_unrelated" : tactic => do
  let mut g ← getMainGoal
  let toClear ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let mut relevant : Std.HashSet FVarId := {}
    for fv in (collectFVars {} target).fvarIds do
      relevant := relevant.insert fv
    let lctx ← getLCtx
    let mut changed := true
    while changed do
      changed := false
      for decl in lctx do
        if decl.isLet && relevant.contains decl.fvarId then
          let val ← instantiateMVars decl.value
          for fv in (collectFVars {} val).fvarIds do
            if !relevant.contains fv then
              relevant := relevant.insert fv
              changed := true
    let mut ids : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail || decl.isLet then continue
      if !(← isProp decl.type) then continue
      let ty ← instantiateMVars decl.type
      let mentionsRelevant := (collectFVars {} ty).fvarIds.any relevant.contains
      if isUsedName decl.userName || !mentionsRelevant then
        ids := ids.push decl.fvarId
    return ids.reverse
  for fv in toClear do
    g ← g.tryClear fv
  replaceMainGoal [g]

elab "ps_briefly " t:tacticSeq : tactic => do
  let before ← saveState
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := ctx.maxHeartbeats / 16 }) do
        evalTactic t)
    fun _ => do
      before.restore
      throwError "failed"

end Termination

macro "ps_smaller" : tactic => `(tactic| first
  | ps_briefly (ps_clear_unrelated; grind only [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])
  | ps_briefly (ps_clear_unrelated; (try simp only [JSInt.toUInt32, js.toUInt32_lt]); simp_all [-Data.EuclideanRing.intDiv, Int32.toInt_add, Int32.toInt_sub, Int.bmod] <;> grind)
  | ps_briefly (ps_clear_unrelated; decreasing_tactic)
  | ps_briefly (ps_clear_unrelated; grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])
  | ps_briefly (ps_clear_used; (first | decreasing_tactic | grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length]))
  | ps_briefly (first | decreasing_tactic | grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length] | (simp_all <;> grind [js.toUInt32_lt, List.length_filter_le, js.filter_size, -> js.uncons_length, -> js.unsnoc_length, -> js.init_length])))
-- Doesn't look at the other calls after one that isn't on something smaller.
macro "ps_ends" : tactic => `(tactic| first | (all_goals ps_smaller) | fail "failed to prove termination")
end «PS-»
