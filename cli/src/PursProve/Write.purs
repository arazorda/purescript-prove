-- | Writes types, expressions and proofs in Lean, and says which definitions they need.
module PursProve.Write where

import Prelude

import Control.Monad.Except (ExceptT, throwError)
import Control.Monad.Writer (Writer)
import Control.Monad.Writer.Class (tell)
import Data.Array (any, concat, concatMap, elem, filter, length, mapWithIndex, null, replicate, snoc, uncons, zipWith, (:))
import Data.Array as Array
import Data.Enum (fromEnum)
import Data.Foldable (foldM, foldMap)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, isNothing, maybe)
import Data.Number.Format (toString)
import Data.String (Pattern(..), Replacement(..), joinWith, stripSuffix)
import Data.String as String
import Data.String.CodeUnits (toCharArray)
import Data.String.CodeUnits as CodeUnits
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst, snd)
import PursProve.CoreFn (Alt, Binder(..), Expr(..), Literal(..), Pos, QName(..), binders, exprPos, noPos, freeLocals, showQName, spine, substitute)
import PursProve.Docs (Ty(..))
import PursProve.Env (Env, classFields, constructed, dataDecl, isModel, isTransparent, splitArrows, splitForalls, typeSpine)

data Node
  = TypeNode QName
  | ClassNode QName
  | RecordNode (Array String)
  | ValueNode QName

derive instance Eq Node
derive instance Ord Node

type W = ExceptT String (Writer (Array Node))

need :: Node -> W Unit
need = tell <<< pure

-- Names

-- | Quoted names can't clash with Lean's keywords. Escapes characters that can break Lean
-- | identifiers or span lines so any record label or synthetic name encodes injectively.
quote :: String -> String
quote name = "«" <> escape name <> "»"

escape :: String -> String
escape "" = "%"
escape name = foldMap char (toCharArray name)
  where
  char c =
    let
      n = fromEnum c
    in
      if c == '%' || c == '«' || c == '»' || n < 32 || (n >= 127 && n <= 159) || n == 0x2028 || n == 0x2029 then
        "%" <> show n <> ";"
      else
        CodeUnits.singleton c

-- | Every translated name starts with this one, which no PureScript name can hide. Lean's
-- | own start with `_root_`, because a PureScript module can define another `List`.
root :: String
root = "«PS-»."

globalName :: QName -> String
globalName (QName home name) = root <> joinWith "." (map quote (String.split (Pattern ".") home)) <> "." <> quote name

ctorName :: QName -> QName -> String
ctorName (QName _ ctor) type_ = globalName type_ <> "." <> quote ctor

className :: QName -> String
className (QName home name) = globalName (QName home (name <> "$Dict"))

recordName :: Array String -> String
recordName labels = root <> quote (braces labels)

braces :: Array String -> String
braces labels = "{" <> joinWith ", " (map escapeLabel labels) <> "}"
  where
  escapeLabel "" = "%"
  escapeLabel label = foldMap char (toCharArray label)
  char c =
    let
      n = fromEnum c
    in
      if c == '%' || c == ',' || c == '{' || c == '}' then
        "%" <> show n <> ";"
      else
        CodeUnits.singleton c

-- | Types and values share one namespace in Lean, so `a` the type becomes `A`.
typeVar :: String -> String
typeVar v = quote (String.toUpper (String.take 1 v) <> String.drop 1 v)

applied :: String -> Array String -> String
applied f args = if null args then f else parens (joinWith " " (f : args))

parens :: String -> String
parens text = "(" <> text <> ")"

arrow :: String -> String -> String
arrow a b = parens (a <> " → " <> b)

-- Types

-- | Expects a normal type.
typeText :: Env -> Ty -> W String
typeText env t = case typeSpine t of
  { head: TCon (QName "Prim" "Function"), args: [ a, b ] } -> arrow <$> typeText env a <*> typeText env b
  { head: TCon (QName "Prim" "Function"), args: [ a ] } -> (\x -> "(fun B => " <> x <> " → B)") <$> typeText env a
  { head: TCon (QName "Prim" "Function"), args: [] } -> pure "(fun A B => A → B)"
  { head: TCon (QName "Prim" "Record"), args: [ row ] } -> do
    fields <- Array.sortWith fst <$> closedRow row
    need (RecordNode (map fst fields))
    applied (recordName (map fst fields)) <$> traverse (typeText env <<< snd) fields
  { head: TCon name, args } -> applied <$> constructor name <*> traverse (typeText env) args
  { head: TVar v, args } -> applied (typeVar v) <$> traverse (typeText env) args
  { head: TForAll v inner } -> (\text -> arrow ("{" <> typeVar v <> " : " <> kindOf env [ inner ] v <> "}") text) <$> typeText env inner
  _ -> throwError "this kind of type isn't supported"
  where
  constructor name = case name of
    QName "Prim" "Int" -> pure "_root_.JSInt"
    QName "Prim" "Number" -> pure "_root_.Float"
    QName "Prim" "Boolean" -> pure "_root_.Bool"
    QName "Prim" "String" -> pure "(_root_.List _root_.UInt16)"
    QName "Prim" "Char" -> pure "_root_.UInt16"
    QName "Prim" "Array" -> pure "_root_.List"
    -- The compiler passes nothing useful for this constraint.
    QName "Prim" "Partial" -> pure "_root_.Unit"
    QName "Data.Unit" "Unit" -> pure "_root_.Unit"
    _
      | isModel name env -> pure (globalName name)
      | Just _ <- classFields env name -> className name <$ need (ClassNode name)
      | Just _ <- dataDecl env name -> globalName name <$ need (TypeNode name)
      | otherwise -> throwError (showQName name <> " isn't supported")
  closedRow = case _ of
    TRowEmpty -> pure []
    TRowCons label field rest -> (Tuple label field : _) <$> closedRow rest
    _ -> throwError "types that take a row aren't supported"

-- | What the docs say the parameters of a type or a class are.
paramKinds :: forall r. { params :: Array String, kind :: Maybe Ty | r } -> Array String
paramKinds { params, kind } = case kind of
  Nothing -> map (const "Type") params
  Just k -> map kindText (splitArrows (splitForalls k).body).args
  where
  kindText = case _ of
    TApp (TApp (TCon (QName "Prim" "Function")) a) b -> arrow (kindText a) (kindText b)
    _ -> "Type"

-- | The docs leave out the kinds of variables, so they are read off how these types use one.
kindOf :: Env -> Array Ty -> String -> String
kindOf env types var = fromMaybe "Type" (Array.head (concatMap uses types))
  where
  uses t = case typeSpine t of
    { head: TForAll v inner } -> if v == var then [] else uses inner
    { head: TRowCons _ a rest } -> uses a <> uses rest
    { head, args } -> concat (zipWith (\kind a -> if a == TVar var then filter (_ /= "Type") [ kind ] else uses a) (kindsFor head args) args)
      <> if head == TVar var && args /= [] then [ joinWith " → " (replicate (length args + 1) "Type") ] else []
  kindsFor head args = case head of
    TCon name | Just decl <- dataDecl env name -> paramKinds decl
    TCon name | Just class_ <- classFields env name -> paramKinds class_
    _ -> map (const "Type") args

binder :: { open :: String, close :: String } -> String -> String -> String
binder { open, close } name type_ = " " <> open <> name <> " : " <> type_ <> close

implicit :: { open :: String, close :: String }
implicit = { open: "{", close: "}" }

explicit :: { open :: String, close :: String }
explicit = { open: "(", close: ")" }

-- Expressions

-- | Matches record what they looked at when asked to, for proofs that a recursion ends.
type Context = { env :: Env, remember :: Boolean }

expression :: Context -> Expr -> W String
expression ctx@{ env } expr = case expr of
  Local x -> pure (quote x)
  Lit l -> literal ctx l
  Abs x body -> (\b -> "(fun " <> quote x <> " => " <> b <> ")") <$> expression ctx body
  Let { recursive: false, binds: [ b ] } body -> (\e rest -> "(let " <> quote b.name <> " := " <> e <> "; " <> rest <> ")") <$> expression ctx b.expr <*> expression ctx body
  Case scrutinees alts -> caseOf ctx scrutinees alts
  Accessor label e -> (_ <> "." <> quote label) <$> expression ctx e
  Update e fields -> (\base new -> "{ " <> base <> " with " <> joinWith ", " new <> " }") <$> expression ctx e <*> traverse (fieldText ctx) fields
  Global _ _ -> call (spine expr)
  App _ _ -> call (spine expr)
  _ -> throwError "a local recursive function isn't supported here"
  where
  call { head, args } = case head, uncons args of
    Global _ (QName "Prim" "undefined"), _ -> pure "(by ps_undefined)"
    -- Some functions have a model for a certain instance.
    Global _ (QName home short), Just { head: Global _ inst, tail }
      | special <- QName home (short <> "." <> showQName inst), isModel special env -> applied (globalName special) <$> traverse (expression ctx) tail
    Global _ name, _ -> reference ctx name args
    _, _ -> applied <$> expression ctx head <*> traverse (expression ctx) args

reference :: Context -> QName -> Array Expr -> W String
reference ctx@{ env } name@(QName home short) args
  | isModel name env = applied (globalName name) <$> traverse (expression ctx) args
  | Just class_ <- Map.lookup name env.members = do
      need (ClassNode class_)
      let member = className class_ <> "." <> quote short
      given <- traverse (expression ctx) args
      pure case uncons given of
        Just { head: dict, tail } -> applied ("(ps_member% " <> dict <> " " <> quote short <> ")") tail
        Nothing -> member
  | Just class_ <- stripSuffix (Pattern "$Dict") short, [ Lit (RecordLit fields) ] <- args = do
      need (ClassNode (QName home class_))
      new <- traverse (fieldText ctx) fields
      pure ("{ " <> joinWith ", " new <> " }")
  | Just type_ <- constructed name env = do
      need (TypeNode type_)
      given <- traverse (expression ctx) args
      pure case uncons given of
        _ | not (isTransparent env type_) -> applied (ctorName name type_) given
        Nothing -> "(fun x => x)"
        Just { head, tail } -> applied head tail
  | otherwise = do
      need (ValueNode name)
      applied (globalName name) <$> traverse (expression ctx) args

fieldText :: Context -> Tuple String Expr -> W String
fieldText ctx (Tuple label e) = (\text -> quote label <> " := " <> text) <$> expression ctx e

literal :: Context -> Literal Expr -> W String
literal ctx = case _ of
  ArrayLit xs -> (\ys -> "[" <> joinWith ", " ys <> "]") <$> traverse (expression ctx) xs
  RecordLit fields -> do
    let labels = Array.sort (map fst fields)
    need (RecordNode labels)
    new <- traverse (fieldText ctx) fields
    pure ("({ " <> joinWith ", " new <> " } : " <> applied (recordName labels) (map (const "_") labels) <> ")")
  BoolLit b -> pure (show b)
  IntLit n -> pure ("(_root_.JSInt.word (" <> n <> " : _root_.Int32))")
  NumberLit n -> pure ("(" <> String.replaceAll (Pattern "+") (Replacement "") (toString n) <> " : _root_.Float)")
  -- Strings are UTF-16 code units, which Lean's own strings are not.
  StringLit s -> pure ("([" <> joinWith ", " (map (show <<< fromEnum) (toCharArray s)) <> "] : _root_.List _root_.UInt16)")
  CharLit c -> pure ("(" <> show (fromEnum c) <> " : _root_.UInt16)")
  BrokenLit -> throwError "text that isn't valid Unicode isn't supported"

-- | When every guard of an alternative fails, matching goes on with the ones after it. The
-- | unguarded ones before it are repeated, though they can't match, because Lean wants to
-- | see all cases covered.
caseOf :: Context -> Array Expr -> Array Alt -> W String
caseOf ctx scrutinees alts = case scrutinees, alts of
  [ s ], [ { binders: [ LitBinder (BoolLit true) ], bodies: [ { guard: Nothing, expr: yes } ] }, { binders: [ b ], bodies: [ { guard: Nothing, expr: no } ] } ]
    | b == LitBinder (BoolLit false) || b == NullBinder ->
        conditional <$> expression ctx s <*> expression ctx yes <*> expression ctx no
  [], _ -> case uncons alts of
    Just { head: { bodies }, tail } -> guarded bodies (\_ -> caseOf ctx [] tail)
    Nothing -> uncovered
  _, [] -> uncovered
  _, _ -> do
    texts <- traverse (expression ctx) scrutinees
    let seen = mapWithIndex (\i text -> if ctx.remember then "SEEN" <> show i <> " : " <> text else text) texts
    let
      match arms = "(match " <> joinWith ", " seen <> " with " <> joinWith " " arms <> ")"
      -- Bind the continuation outside the arm so pattern variables cannot
      -- shadow free variables in later alternatives. Each suffix occurs once.
      compile index plain remaining = case Array.span isPlain remaining of
        { init, rest } -> do
          prefix <- traverse (\alt -> arm alt (\_ -> uncovered)) init
          case uncons rest of
            Nothing -> if null prefix then uncovered else pure (match (plain <> prefix))
            Just { head, tail } -> do
              let name = "NEXT" <> show index
              let next _ = pure ("(" <> name <> " ())")
              current <- arm head next
              fallback <- compile (index + 1) (plain <> prefix) tail
              let wildcard = "| " <> joinWith ", " (map (const "_") texts) <> " => " <> name <> " ()"
              let
                total = Array.all
                  ( \b -> case b of
                      NullBinder -> true
                      VarBinder _ -> true
                      LitBinder (IntLit _) -> true
                      LitBinder (StringLit _) -> true
                      LitBinder (NumberLit _) -> true
                      LitBinder (CharLit _) -> true
                      _ -> false
                  )
                  head.binders
              let arms = plain <> prefix <> [ current ] <> (if total then [] else [ wildcard ])
              pure ("(let " <> name <> " := fun (_ : Unit) => " <> fallback <> "; " <> match arms <> ")")
    compile 0 [] alts
  where
  arm alt next = do
    { patterns, tests } <- patternsOf ctx.env alt.binders
    body <- guarded alt.bodies next
    whole <- if null tests then pure body else conditional (joinWith " ∧ " tests) body <$> next unit
    pure ("| " <> joinWith ", " patterns <> " => " <> whole)
  uncovered = throwError "a `case` that doesn't cover everything isn't supported"
  conditional test yes no = "(if " <> test <> " then " <> yes <> " else " <> no <> ")"
  isPlain alt = any (isNothing <<< _.guard) alt.bodies && not (any isTest (concatMap binders alt.binders))
  isTest = case _ of
    LitBinder (IntLit _) -> true
    LitBinder (NumberLit _) -> true
    LitBinder (StringLit _) -> true
    LitBinder (CharLit _) -> true
    _ -> false
  guarded bodies rest = case uncons bodies of
    Nothing -> rest unit
    Just { head: { guard: Nothing, expr } } -> expression ctx expr
    Just { head: { guard: Just g, expr }, tail } -> conditional <$> expression ctx g <*> expression ctx expr <*> guarded tail rest

type Pattern' = { text :: String, tests :: Array String }

patternsOf :: Env -> Array Binder -> W { patterns :: Array String, tests :: Array String }
patternsOf env bs = do
  found <- for (mapWithIndex Tuple bs) \(Tuple i b) -> pattern env ("LIT" <> show i) b
  pure { patterns: map _.text found, tests: concatMap _.tests found }

-- | Lean can't match on numbers and strings, so those become tests on a fresh variable.
-- | PureScript variables can't start with a capital.
pattern :: Env -> String -> Binder -> W Pattern'
pattern env fresh = case _ of
  NullBinder -> pure { text: "_", tests: [] }
  VarBinder x -> pure { text: quote x, tests: [] }
  NamedBinder x b -> (\p -> p { text = quote x <> "@" <> p.text }) <$> pattern env fresh b
  LitBinder l -> case l of
    BoolLit b -> pure { text: show b, tests: [] }
    ArrayLit bs -> nested bs \ps -> "[" <> joinWith ", " ps <> "]"
    RecordLit [] -> pure { text: "_", tests: [] }
    RecordLit fields -> nested (map snd fields) \ps -> "{ " <> joinWith ", " (zipWith (\(Tuple label _) p -> quote label <> " := " <> p) fields ps) <> ", .. }"
    IntLit n -> test " == " (IntLit n)
    -- Unlike `=`, this says that 0.0 and -0.0 are the same, as JavaScript does.
    NumberLit n -> test " == " (NumberLit n)
    StringLit s -> test " = " (StringLit s)
    CharLit c -> test " = " (CharLit c)
    BrokenLit -> test " = " BrokenLit
  CtorBinder ctor type_ bs -> do
    need (TypeNode type_)
    nested bs if isTransparent env type_ then joinWith " " else applied (ctorName ctor type_)
  where
  test op l = (\text -> { text: fresh, tests: [ fresh <> op <> text ] }) <$> literal { env, remember: false } l
  nested bs write = do
    ps <- for (mapWithIndex Tuple bs) \(Tuple i b) -> pattern env (fresh <> "_" <> show i) b
    pure { text: write (map _.text ps), tests: concatMap _.tests ps }

-- Proofs

type Step = { text :: String, pos :: Pos }

proof :: Env -> Expr -> W (Array Step)
proof env = map _.steps <<< go 1 "  "
  where
  ctx = { env, remember: false }
  go next indent expr = case expr of
    Let { recursive: false, binds: [ b ] } rest -> go next indent (substitute b.name b.expr rest)
    Case scrutinees alts -> do
      texts <- for (mapWithIndex Tuple scrutinees) \(Tuple i s) -> do
        text <- append "ps_any% " <$> expression ctx s
        -- Says what the variable is, when the proof goes on to use it by name.
        pure case s of
          Local x | not (elem x (concatMap (concatMap (freeLocals <<< _.expr) <<< _.bodies) alts)) -> text
          _ -> "case" <> show i <> " : " <> text
      { next: next', arms } <- foldM
        ( \acc alt -> do
            { patterns, tests } <- patternsOf env alt.binders
            case alt.bodies, tests of
              [ { guard: Nothing, expr: e } ], [] -> do
                body <- go acc.next (indent <> "  ") e
                pure
                  { next: body.next
                  , arms: snoc acc.arms ([ { text: indent <> "| " <> joinWith ", " patterns <> " =>", pos: exprPos e } ] <> body.steps)
                  }
              _, _ -> throwError "the cases of a proof can't use guards or number, string or character patterns; use `case x == 0 of` instead"
        )
        { next, arms: [] }
        alts
      pure { next: next', steps: [ { text: indent <> "match " <> joinWith ", " texts <> " with", pos: maybe noPos _.pos (Array.head (concat arms)) } ] <> concat arms }
    _ -> case spine expr of
      { head: Global pos (QName "Proof" "qed"), args: [] } -> pure { next, steps: [ { text: indent <> "ps_close", pos } ] }
      { head: Global pos (QName "Proof" "by"), args: [ Lit (ArrayLit used) ] } -> do
        named <- for (mapWithIndex Tuple used) \(Tuple i fact) -> do
          text <- expression ctx fact
          pure { text: indent <> "have USED" <> show (i + 1) <> " := " <> text, pos: exprPos fact }
        pure { next, steps: snoc named { text: indent <> "ps_close", pos } }
      { head: Global pos (QName "Proof" "claim"), args: [ law, reason1, reason2 ] } -> do
        lawText <- expression ctx law
        let claimPos = let p = exprPos law in if p == noPos then pos else p
        first <- go (next + 1) (indent <> "  ") reason1
        rest <- go first.next indent reason2
        pure
          { next: rest.next
          , steps: [ { text: indent <> "have CLAIM" <> show next <> " : ps_any% " <> lawText <> " := by", pos: claimPos } ] <> first.steps <> rest.steps
          }
      _ -> throwError "a proof must be built from `case`, `claim`, `qed` and `by [...]`"
