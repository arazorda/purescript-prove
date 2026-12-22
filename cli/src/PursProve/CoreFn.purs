-- | The compiler's CoreFn output, and ways to take its expressions apart.
module PursProve.CoreFn where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (class DecodeJson, JsonDecodeError(..), decodeJson, (.:), (.:?))
import Data.Array (any, concatMap, filter, foldl, foldr, nub, null, snoc, uncons, (:))
import Data.Const (Const(..))
import Data.Either (Either(..), hush)
import Data.Foldable (foldM, foldMap)
import Data.Identity (Identity(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe, maybe)
import Data.Newtype (un)
import Data.Number.Format (fixed, toStringWith)
import Data.Set (Set)
import Data.Set as Set
import Data.String (joinWith)
import Data.String.CodeUnits (toChar)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), snd)
import Control.Monad.State (State, evalState)
import Control.Monad.State.Class (get, put)
import Foreign.Object (Object)

-- | A module name and a name defined in it.
data QName = QName String String

derive instance Eq QName
derive instance Ord QName

showQName :: QName -> String
showQName (QName home name) = home <> "." <> name

type Pos = { line :: Int, column :: Int }

data Literal a
  = IntLit String
  | NumberLit Number
  | BoolLit Boolean
  | StringLit String
  | CharLit Char
  | ArrayLit (Array a)
  | RecordLit (Array (Tuple String a))
  -- | Text that isn't valid Unicode.
  | BrokenLit

derive instance Eq a => Eq (Literal a)

data Binder
  = NullBinder
  | VarBinder String
  | NamedBinder String Binder
  | LitBinder (Literal Binder)
  -- | Constructor and type.
  | CtorBinder QName QName (Array Binder)

derive instance Eq Binder

data Expr
  = Local String
  -- | Proofs end in these, so they have the positions that errors are shown at.
  | Global Pos QName
  | Lit (Literal Expr)
  | App Expr Expr
  | Abs String Expr
  | Let Group Expr
  | Case (Array Expr) (Array Alt)
  | Accessor String Expr
  | Update Expr (Array (Tuple String Expr))
  -- | What the compiler puts where a constructor is defined.
  | Constructor

derive instance Eq Expr

-- | The first body whose guard holds is taken, or else the next alternative.
type Alt = { binders :: Array Binder, bodies :: Array { guard :: Maybe Expr, expr :: Expr } }

-- | A dictionary is one that the compiler made to share it.
type Bind = { name :: String, pos :: Pos, dictionary :: Boolean, expr :: Expr }

type Group = { recursive :: Boolean, binds :: Array Bind }

type Module =
  { name :: String
  , path :: String
  , imports :: Array String
  , groups :: Array Group
  }

-- Decoding

decodeModule :: Json -> Either JsonDecodeError Module
decodeModule json = do
  o <- decodeJson json
  imports :: Array { moduleName :: Array String } <- o .: "imports"
  { name: _, path: _, imports: map (joinWith "." <<< _.moduleName) imports, groups: _ }
    <$> (joinWith "." <$> o .: "moduleName")
    <*> o .: "modulePath"
    <*> (traverse decodeGroup =<< o .: "decls")

decodePos :: Object Json -> Either JsonDecodeError Pos
decodePos o = do
  span :: { start :: Tuple Int Int } <- o .: "sourceSpan"
  let Tuple line column = span.start
  pure { line, column }

decodeGroup :: Object Json -> Either JsonDecodeError Group
decodeGroup o = o .: "bindType" >>= case _ of
  "Rec" -> { recursive: true, binds: _ } <$> (traverse decodeBind =<< o .: "binds")
  _ -> { recursive: false, binds: _ } <<< pure <$> decodeBind o

decodeBind :: Object Json -> Either JsonDecodeError Bind
decodeBind o = do
  expr <- o .: "expression"
  meta :: Maybe { metaType :: String } <- (_ .: "meta") =<< (_ .: "annotation") =<< o .: "expression"
  { name: _, pos: _, dictionary: map _.metaType meta == Just "IsSyntheticApp", expr } <$> o .: "identifier" <*> (decodePos =<< o .: "annotation")

type JsonName = { moduleName :: Array String, identifier :: String }

fromJsonName :: JsonName -> QName
fromJsonName { moduleName, identifier } = QName (joinWith "." moduleName) identifier

instance DecodeJson a => DecodeJson (Literal a) where
  decodeJson json = do
    o <- decodeJson json
    kind <- o .: "literalType"
    case kind of
      -- A Number, because the smallest Int is written as the negation of 2147483648.
      "IntLiteral" -> IntLit <<< toStringWith (fixed 0) <$> o .: "value"
      "NumberLiteral" -> NumberLit <$> o .: "value"
      "BooleanLiteral" -> BoolLit <$> o .: "value"
      "StringLiteral" -> Right (maybe BrokenLit StringLit (hush (o .: "value")))
      "CharLiteral" -> Right (maybe BrokenLit CharLit (toChar =<< hush (o .: "value")))
      "ArrayLiteral" -> ArrayLit <$> o .: "value"
      _ -> RecordLit <$> o .: "value"

instance DecodeJson Binder where
  decodeJson json = do
    o <- decodeJson json
    kind <- o .: "binderType"
    case kind of
      "NullBinder" -> pure NullBinder
      "VarBinder" -> VarBinder <$> o .: "identifier"
      "NamedBinder" -> NamedBinder <$> o .: "identifier" <*> o .: "binder"
      "LiteralBinder" -> LitBinder <$> o .: "literal"
      _ -> CtorBinder <$> (fromJsonName <$> o .: "constructorName") <*> (fromJsonName <$> o .: "typeName") <*> o .: "binders"

instance DecodeJson Expr where
  decodeJson json = do
    o <- decodeJson json
    kind <- o .: "type"
    case kind of
      "Var" -> do
        value <- o .: "value"
        name <- value .: "identifier"
        home <- value .:? "moduleName"
        pos <- decodePos =<< o .: "annotation"
        pure (maybe (Local name) (\m -> Global pos (QName (joinWith "." m) name)) home)
      "Literal" -> Lit <$> o .: "value"
      "App" -> App <$> o .: "abstraction" <*> o .: "argument"
      "Abs" -> Abs <$> o .: "argument" <*> o .: "body"
      "Let" -> flip (foldr Let) <$> (traverse decodeGroup =<< o .: "binds") <*> o .: "expression"
      "Case" -> Case <$> o .: "caseExpressions" <*> (traverse alternative =<< o .: "caseAlternatives")
      "Accessor" -> Accessor <$> o .: "fieldName" <*> o .: "expression"
      "ObjectUpdate" -> Update <$> o .: "expression" <*> o .: "updates"
      "Constructor" -> pure Constructor
      _ -> Left (TypeMismatch ("expression type " <> kind))
    where
    alternative o = do
      guarded <- o .: "isGuarded"
      { binders: _, bodies: _ } <$> o .: "binders" <*>
        if guarded then map body <$> o .: "expressions" else pure <<< { guard: Nothing, expr: _ } <$> o .: "expression"

    body :: { guard :: Expr, expression :: Expr } -> { guard :: Maybe Expr, expr :: Expr }
    body { guard, expression } = { guard: if isTrue guard then Nothing else Just guard, expr: expression }
    isTrue = case _ of
      Lit (BoolLit true) -> true
      Global _ (QName "Data.Boolean" "otherwise") -> true
      _ -> false

-- Expressions.

-- | What `Global` needs when there is no such place.
noPos :: Pos
noPos = { line: 0, column: 0 }

global :: String -> String -> Expr
global home name = Global noPos (QName home name)

spine :: Expr -> { head :: Expr, args :: Array Expr }
spine = go []
  where
  go args = case _ of
    App f a -> go (a : args) f
    head -> { head, args }

apply' :: Expr -> Array Expr -> Expr
apply' = foldl App

abstract :: Array String -> Expr -> Expr
abstract names body = foldr Abs body names

-- | Where the first name in an expression is.
exprPos :: Expr -> Pos
exprPos e = case (spine e).head of
  Global pos _ -> pos
  _ -> noPos

traverseParts :: forall f. Applicative f => (Expr -> f Expr) -> Expr -> f Expr
traverseParts go = case _ of
  Lit (ArrayLit xs) -> Lit <<< ArrayLit <$> traverse go xs
  Lit (RecordLit fields) -> Lit <<< RecordLit <$> traverse (traverse go) fields
  App f a -> App <$> go f <*> go a
  Abs x b -> Abs x <$> go b
  Let group b -> (\binds -> Let group { binds = binds }) <$> traverse (\i -> i { expr = _ } <$> go i.expr) group.binds <*> go b
  Case ss alts -> Case <$> traverse go ss <*> traverse (\alt -> alt { bodies = _ } <$> traverse body alt.bodies) alts
  Accessor l e -> Accessor l <$> go e
  Update e fields -> Update <$> go e <*> traverse (traverse go) fields
  e -> pure e
  where
  body { guard, expr } = { guard: _, expr: _ } <$> traverse go guard <*> go expr

parts :: Expr -> Array Expr
parts = un Const <<< traverseParts (Const <<< pure)

-- | An expression and everything in it.
everything :: Expr -> Array Expr
everything e = e : concatMap everything (parts e)

-- | Rewrites an expression, after everything in it.
rewrite :: (Expr -> Expr) -> Expr -> Expr
rewrite f e = f (un Identity (traverseParts (Identity <<< rewrite f) e))

substitute :: String -> Expr -> Expr -> Expr
substitute name e = substituteMany (Map.singleton name e)

-- | Capture-avoiding simultaneous substitution of free locals.
substituteMany :: Map String Expr -> Expr -> Expr
substituteMany initial
  | Map.isEmpty initial = identity
  | otherwise = go initial (freeIn initial)
      where
      freeIn :: Map String Expr -> Set String
      freeIn = foldMap (Set.fromFoldable <<< freeLocals)

      freshName :: Set String -> String -> String
      freshName used x = if Set.member x used then freshName used (x <> "'") else x

      renameBinder :: Map String String -> Binder -> Binder
      renameBinder renamed = case _ of
        VarBinder x -> VarBinder (fromMaybe x (Map.lookup x renamed))
        NamedBinder x b -> NamedBinder (fromMaybe x (Map.lookup x renamed)) (renameBinder renamed b)
        CtorBinder ctor type_ bs -> CtorBinder ctor type_ (map (renameBinder renamed) bs)
        LitBinder (ArrayLit bs) -> LitBinder (ArrayLit (map (renameBinder renamed) bs))
        LitBinder (RecordLit fields) -> LitBinder (RecordLit (map (map (renameBinder renamed)) fields))
        b -> b

      enterScope :: Map String Expr -> Set String -> Array String -> Array Expr -> { renamed :: Map String String, inner :: Map String Expr, innerFree :: Set String }
      enterScope env envFree vs scopes =
        let
          shadowed = any (\v -> Map.member v env) vs
          env' = if shadowed then foldl (flip Map.delete) env vs else env
        in
          if Map.isEmpty env' then { renamed: Map.empty, inner: Map.empty, innerFree: Set.empty }
          else
            let
              envFree' = if shadowed then freeIn env' else envFree
            in
              if not (any (\v -> Set.member v envFree') vs) then { renamed: Map.empty, inner: env', innerFree: envFree' }
              else
                let
                  freeScopes = Set.fromFoldable (concatMap freeLocals scopes)
                  active = Map.filterKeys (flip Set.member freeScopes) env'
                in
                  if Map.isEmpty active then { renamed: Map.empty, inner: Map.empty, innerFree: Set.empty }
                  else
                    let
                      captureRisk = freeIn active
                      colliding = nub (filter (\v -> Set.member v captureRisk) vs)
                    in
                      if null colliding then { renamed: Map.empty, inner: active, innerFree: captureRisk }
                      else
                        let
                          avoid0 = foldl Set.union (Set.union captureRisk (Set.fromFoldable vs)) (map allLocals scopes)
                          step { avoid, renamed, inner, innerFree } v =
                            let
                              v' = freshName avoid v
                            in
                              { avoid: Set.insert v' avoid
                              , renamed: Map.insert v v' renamed
                              , inner: Map.insert v (Local v') inner
                              , innerFree: Set.insert v' innerFree
                              }
                          built = foldl step { avoid: avoid0, renamed: Map.empty, inner: active, innerFree: captureRisk } colliding
                        in
                          { renamed: built.renamed, inner: built.inner, innerFree: built.innerFree }

      go :: Map String Expr -> Set String -> Expr -> Expr
      go env envFree
        | Map.isEmpty env = identity
        | otherwise = case _ of
            Local x -> fromMaybe (Local x) (Map.lookup x env)
            Lit (ArrayLit xs) -> Lit (ArrayLit (map (go env envFree) xs))
            Lit (RecordLit fields) -> Lit (RecordLit (map (map (go env envFree)) fields))
            App f a -> App (go env envFree f) (go env envFree a)
            Abs x b ->
              let
                { renamed, inner, innerFree } = enterScope env envFree [ x ] [ b ]
                x' = fromMaybe x (Map.lookup x renamed)
              in
                Abs x' (go inner innerFree b)
            Let group b ->
              let
                names = map _.name group.binds
              in
                if group.recursive then
                  let
                    scopes = b : map _.expr group.binds
                    { renamed, inner, innerFree } = enterScope env envFree names scopes
                    binds' = map (\i -> i { name = fromMaybe i.name (Map.lookup i.name renamed), expr = go inner innerFree i.expr }) group.binds
                  in
                    Let group { binds = binds' } (go inner innerFree b)
                else
                  let
                    { renamed, inner, innerFree } = enterScope env envFree names [ b ]
                    binds' = map (\i -> i { name = fromMaybe i.name (Map.lookup i.name renamed), expr = go env envFree i.expr }) group.binds
                  in
                    Let group { binds = binds' } (go inner innerFree b)
            Case ss alts ->
              Case (map (go env envFree) ss) (map alt alts)
              where
              alt a =
                let
                  pvars = concatMap patternVars a.binders
                  scopes = concatMap (\{ guard, expr } -> maybe [ expr ] (\g -> [ g, expr ]) guard) a.bodies
                  { renamed, inner, innerFree } = enterScope env envFree pvars scopes
                  binders' = if Map.isEmpty renamed then a.binders else map (renameBinder renamed) a.binders
                  bodies' = map (\{ guard, expr } -> { guard: go inner innerFree <$> guard, expr: go inner innerFree expr }) a.bodies
                in
                  { binders: binders', bodies: bodies' }
            Accessor l e -> Accessor l (go env envFree e)
            Update e fields -> Update (go env envFree e) (map (map (go env envFree)) fields)
            other -> other

-- | The binders in a binder, and the binder.
binders :: Binder -> Array Binder
binders b = b : concatMap binders case b of
  NamedBinder _ inner -> [ inner ]
  CtorBinder _ _ inner -> inner
  LitBinder (ArrayLit inner) -> inner
  LitBinder (RecordLit inner) -> map snd inner
  _ -> []

patternVars :: Binder -> Array String
patternVars = concatMap name <<< binders
  where
  name = case _ of
    VarBinder x -> [ x ]
    NamedBinder x _ -> [ x ]
    _ -> []

-- | Every definition an expression refers to, including the constructors it matches on.
globals :: Expr -> Array QName
globals = nub <<< concatMap go <<< everything
  where
  go = case _ of
    Global _ name -> [ name ]
    Case _ alts -> concatMap ctor (concatMap binders (concatMap _.binders alts))
    _ -> []
  ctor = case _ of
    CtorBinder name _ _ -> [ name ]
    _ -> []

-- | Every local name that appears anywhere in an expression, free or bound.
allLocals :: Expr -> Set String
allLocals = go Set.empty
  where
  go acc = case _ of
    Local x -> Set.insert x acc
    Lit (ArrayLit xs) -> foldl go acc xs
    Lit (RecordLit fields) -> foldl (\a (Tuple _ e) -> go a e) acc fields
    App f a -> go (go acc f) a
    Abs x b -> go (Set.insert x acc) b
    Let group b -> go (foldl (\a i -> go (Set.insert i.name a) i.expr) acc group.binds) b
    Case ss alts -> foldl alt (foldl go acc ss) alts
    Accessor _ e -> go acc e
    Update e fields -> foldl (\a (Tuple _ v) -> go a v) (go acc e) fields
    _ -> acc
  alt acc { binders: bs, bodies } =
    foldl body (foldl (flip Set.insert) acc (concatMap patternVars bs)) bodies
  body acc { guard, expr } = go (maybe acc (go acc) guard) expr

-- | The locals an expression takes from around it.
freeLocals :: Expr -> Array String
freeLocals = nub <<< go Set.empty
  where
  go bound = case _ of
    Local x -> if Set.member x bound then [] else [ x ]
    Lit (ArrayLit xs) -> concatMap (go bound) xs
    Lit (RecordLit fields) -> concatMap (go bound <<< snd) fields
    App f a -> go bound f <> go bound a
    Abs x b -> go (Set.insert x bound) b
    Let group b ->
      let
        bound' = foldl (flip Set.insert) bound (map _.name group.binds)
        rhsBound = if group.recursive then bound' else bound
      in
        concatMap (go rhsBound <<< _.expr) group.binds <> go bound' b
    Case ss alts -> concatMap (go bound) ss <> concatMap (alt bound) alts
    Accessor _ e -> go bound e
    Update e fields -> go bound e <> concatMap (go bound <<< snd) fields
    _ -> []
  alt bound { binders: bs, bodies } =
    let
      bound' = foldl (flip Set.insert) bound (concatMap patternVars bs)
    in
      concatMap (\{ guard, expr } -> maybe [] (go bound') guard <> go bound' expr) bodies

-- | Gives every local binder in an expression its own name, keeping the first occurrence
-- | of each name unchanged unless it would shadow a free local.
freshenLocals :: Expr -> Expr
freshenLocals root = evalState (go Map.empty root) { seen: Set.fromFoldable (freeLocals root), reserved: allLocals root }
  where
  alloc :: String -> State { seen :: Set String, reserved :: Set String } String
  alloc x = do
    s <- get
    if not (Set.member x s.seen) then do
      put s { seen = Set.insert x s.seen, reserved = Set.insert x s.reserved }
      pure x
    else do
      let x' = pick s.reserved x 1
      put s { seen = Set.insert x' s.seen, reserved = Set.insert x' s.reserved }
      pure x'

  pick :: Set String -> String -> Int -> String
  pick reserved base n =
    let
      candidate = base <> "'" <> show n
    in
      if Set.member candidate reserved then pick reserved base (n + 1) else candidate

  freshenBinder :: Map String String -> Binder -> State { seen :: Set String, reserved :: Set String } (Tuple (Map String String) Binder)
  freshenBinder subst = case _ of
    VarBinder x -> do
      x' <- alloc x
      pure (Tuple (Map.insert x x' subst) (VarBinder x'))
    NamedBinder x b -> do
      x' <- alloc x
      Tuple subst' b' <- freshenBinder (Map.insert x x' subst) b
      pure (Tuple subst' (NamedBinder x' b'))
    CtorBinder ctor type_ bs -> do
      Tuple subst' bs' <- freshenBinders subst bs
      pure (Tuple subst' (CtorBinder ctor type_ bs'))
    LitBinder (ArrayLit bs) -> do
      Tuple subst' bs' <- freshenBinders subst bs
      pure (Tuple subst' (LitBinder (ArrayLit bs')))
    LitBinder (RecordLit fields) -> do
      Tuple subst' fields' <- foldM
        (\(Tuple s acc) (Tuple l b) -> freshenBinder s b <#> \(Tuple s' b') -> Tuple s' (snoc acc (Tuple l b')))
        (Tuple subst [])
        fields
      pure (Tuple subst' (LitBinder (RecordLit fields')))
    b -> pure (Tuple subst b)

  freshenBinders subst bs = foldM
    (\(Tuple s acc) b -> freshenBinder s b <#> \(Tuple s' b') -> Tuple s' (snoc acc b'))
    (Tuple subst [])
    bs

  go :: Map String String -> Expr -> State { seen :: Set String, reserved :: Set String } Expr
  go subst = case _ of
    Local x -> pure (Local (fromMaybe x (Map.lookup x subst)))
    Lit (ArrayLit xs) -> Lit <<< ArrayLit <$> traverse (go subst) xs
    Lit (RecordLit fields) -> Lit <<< RecordLit <$> traverse (traverse (go subst)) fields
    App f a -> App <$> go subst f <*> go subst a
    Abs x b -> do
      x' <- alloc x
      Abs x' <$> go (Map.insert x x' subst) b
    Let group b ->
      if group.recursive then do
        Tuple subst' renamedBinds <- foldM
          (\(Tuple s acc) i -> alloc i.name <#> \n' -> Tuple (Map.insert i.name n' s) (snoc acc i { name = n' }))
          (Tuple subst [])
          group.binds
        binds' <- traverse (\i -> i { expr = _ } <$> go subst' i.expr) renamedBinds
        Let group { binds = binds' } <$> go subst' b
      else do
        exprs' <- traverse (\i -> i { expr = _ } <$> go subst i.expr) group.binds
        Tuple subst' binds' <- foldM
          (\(Tuple s acc) i -> alloc i.name <#> \n' -> Tuple (Map.insert i.name n' s) (snoc acc i { name = n' }))
          (Tuple subst [])
          exprs'
        Let group { binds = binds' } <$> go subst' b
    Case ss alts -> do
      ss' <- traverse (go subst) ss
      alts' <- traverse alt alts
      pure (Case ss' alts')
      where
      alt a = do
        Tuple subst' binders' <- freshenBinders subst a.binders
        bodies' <- traverse (\{ guard, expr } -> { guard: _, expr: _ } <$> traverse (go subst') guard <*> go subst' expr) a.bodies
        pure { binders: binders', bodies: bodies' }
    Accessor l e -> Accessor l <$> go subst e
    Update e fields -> Update <$> go subst e <*> traverse (traverse (go subst)) fields
    other -> pure other

-- | Passes arguments to a function, by putting them in its body without capturing variables.
beta :: Expr -> Array Expr -> Expr
beta f given = case f, uncons given of
  Abs x body, Just { head, tail } -> beta (substitute x head body) tail
  _, _ -> apply' f given
