-- | The compiler's CoreFn output, and ways to take its expressions apart.
module PursProve.CoreFn where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (class DecodeJson, JsonDecodeError(..), decodeJson, (.:), (.:?))
import Data.Array (any, concatMap, elem, filter, foldl, foldr, nub, uncons, (:))
import Data.Const (Const(..))
import Data.Either (Either(..), hush)
import Data.Identity (Identity(..))
import Data.Maybe (Maybe(..), maybe)
import Data.Newtype (un)
import Data.Number.Format (fixed, toStringWith)
import Data.String (Pattern(..), contains, joinWith)
import Data.String.CodeUnits (toChar)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), snd)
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
  , foreigns :: Array String
  , groups :: Array Group
  }

-- Decoding

decodeModule :: Json -> Either JsonDecodeError Module
decodeModule json = do
  o <- decodeJson json
  imports :: Array { moduleName :: Array String } <- o .: "imports"
  { name: _, path: _, imports: map (joinWith "." <<< _.moduleName) imports, foreigns: _, groups: _ }
    <$> (joinWith "." <$> o .: "moduleName")
    <*> o .: "modulePath"
    <*> o .: "foreign"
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

-- Expressions. The compiler gives every local its own name, so nothing here looks out
-- for two that are the same.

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
substitute name e = rewrite case _ of
  Local x | x == name -> e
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

-- | The locals an expression takes from around it.
freeLocals :: Expr -> Array String
freeLocals e = filter (\x -> not (elem x (concatMap bound inside))) (nub (concatMap local inside))
  where
  inside = everything e
  local = case _ of
    Local x -> [ x ]
    _ -> []
  bound = case _ of
    Abs x _ -> [ x ]
    Let group _ -> map _.name group.binds
    Case _ alts -> concatMap patternVars (concatMap _.binders alts)
    _ -> []

-- | Passes arguments to a function, by putting them in its body. The names inside the
-- | function get more quotes than any in the arguments, to keep them apart.
beta :: Expr -> Array Expr -> Expr
beta function args = go (rename function) args
  where
  go f given = case f, uncons given of
    Abs x body, Just { head, tail } -> go (substitute x head body) tail
    _, _ -> apply' f given
  free = freeLocals function
  taken = free <> concatMap freeLocals args
  new x = if elem x free then x else x <> quotes "'"
  quotes q = if any (contains (Pattern q)) taken then quotes (q <> "'") else q
  rename = rewrite case _ of
    Local x -> Local (new x)
    Abs x b -> Abs (new x) b
    Let group b -> Let group { binds = map (\i -> i { name = new i.name }) group.binds } b
    Case ss alts -> Case ss (map (\alt -> alt { binders = map binder alt.binders }) alts)
    e -> e
  binder = case _ of
    VarBinder x -> VarBinder (new x)
    NamedBinder x b -> NamedBinder (new x) (binder b)
    CtorBinder ctor type_ bs -> CtorBinder ctor type_ (map binder bs)
    LitBinder (ArrayLit bs) -> LitBinder (ArrayLit (map binder bs))
    LitBinder (RecordLit fields) -> LitBinder (RecordLit (map (map binder) fields))
    b -> b
