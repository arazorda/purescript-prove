-- | The parts of the compiler's CoreFn output that the checker reads.
module PursProve.CoreFn
  ( Alt
  , Bind
  , Binder(..)
  , Body(..)
  , Expr(..)
  , Group
  , Literal(..)
  , Module
  , Pos
  , QName(..)
  , decodeModule
  , decodeSpan
  , exprPos
  , noPos
  , showQName
  ) where

import Prelude

import Data.Argonaut.Core (Json, isNull, toString)
import Data.Argonaut.Decode (JsonDecodeError(..), decodeJson, (.:), (.:?))
import Data.Either (Either(..))
import Data.Maybe (Maybe(..), maybe)
import Data.Number.Format (fixed, toStringWith)
import Data.Number.Format (toString) as Number
import Data.String (joinWith)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..))
import Foreign.Object (Object)

-- | A module name and a name defined in it.
data QName = QName String String

derive instance Eq QName
derive instance Ord QName

showQName :: QName -> String
showQName (QName m n) = m <> "." <> n

type Pos = { line :: Int, column :: Int }

noPos :: Pos
noPos = { line: 0, column: 0 }

data Literal a
  = IntLit String
  | NumberLit String
  | BoolLit Boolean
  | StringLit String
  | CharLit String
  | ArrayLit (Array a)
  | RecordLit (Array (Tuple String a))
  | OtherLit String

derive instance Eq a => Eq (Literal a)

data Binder
  = NullBinder
  | VarBinder String
  | NamedBinder String Binder
  | LitBinder (Literal Binder)
  | CtorBinder QName String (Array Binder)

derive instance Eq Binder

data Expr
  = Local Pos String
  | Global Pos QName
  | Lit Pos (Literal Expr)
  -- | The flag marks applications the compiler added to pass type class instances.
  | App Pos Boolean Expr Expr
  | Abs Pos String Expr
  | Let Pos (Array Group) Expr
  | Case Pos (Array Expr) (Array Alt)
  | Accessor Pos String Expr
  | Update Pos Expr (Array (Tuple String Expr))
  -- | Type name and constructor name.
  | Constructor Pos String String

derive instance Eq Expr

type Alt = { binders :: Array Binder, body :: Body }

data Body
  = Plain Expr
  | Guarded (Array { guard :: Expr, expr :: Expr })

derive instance Eq Body

type Bind = { name :: String, pos :: Pos, expr :: Expr }

type Group = { recursive :: Boolean, binds :: Array Bind }

type Module =
  { name :: String
  , path :: String
  , imports :: Array String
  , foreigns :: Array String
  , groups :: Array Group
  }

exprPos :: Expr -> Pos
exprPos = case _ of
  Local p _ -> p
  Global p _ -> p
  Lit p _ -> p
  App p _ _ _ -> p
  Abs p _ _ -> p
  Let p _ _ -> p
  Case p _ _ -> p
  Accessor p _ _ -> p
  Update p _ _ -> p
  Constructor p _ _ -> p

type Decode a = Json -> Either JsonDecodeError a

decodeModule :: Decode Module
decodeModule json = do
  o <- decodeJson json
  name <- moduleName =<< o .: "moduleName"
  path <- o .: "modulePath"
  importObjects <- o .: "imports"
  imports <- traverse (\(i :: Object Json) -> moduleName =<< i .: "moduleName") importObjects
  foreigns <- o .: "foreign"
  groups <- traverse decodeGroup =<< o .: "decls"
  pure { name, path, imports, foreigns, groups }

moduleName :: Decode String
moduleName json = joinWith "." <$> decodeJson json

decodeQName :: Decode QName
decodeQName json = do
  o <- decodeJson json
  QName <$> (moduleName =<< o .: "moduleName") <*> o .: "identifier"

decodePos :: Object Json -> Either JsonDecodeError Pos
decodePos o = decodeSpan =<< o .: "annotation"

decodeSpan :: Object Json -> Either JsonDecodeError Pos
decodeSpan o = do
  span <- o .: "sourceSpan"
  start <- span .: "start"
  pure case start of
    [ line, column ] -> { line, column }
    _ -> noPos

metaType :: Object Json -> Either JsonDecodeError (Maybe String)
metaType o = do
  ann <- o .: "annotation"
  meta <- ann .: "meta"
  if isNull meta then pure Nothing
  else do
    m <- decodeJson meta
    m .:? "metaType"

decodeGroup :: Decode Group
decodeGroup json = do
  o <- decodeJson json
  kind <- o .: "bindType"
  case kind of
    "NonRec" -> do
      one <- decodeBind json
      pure { recursive: false, binds: [ one ] }
    "Rec" -> do
      binds <- traverse decodeBind =<< o .: "binds"
      pure { recursive: true, binds }
    _ -> Left (TypeMismatch ("bindType " <> kind))

decodeBind :: Decode Bind
decodeBind json = do
  o <- decodeJson json
  name <- o .: "identifier"
  pos <- decodePos o
  expr <- decodeExpr =<< o .: "expression"
  pure { name, pos, expr }

decodeLiteral :: forall a. Decode a -> Decode (Literal a)
decodeLiteral item json = do
  o <- decodeJson json
  kind <- o .: "literalType"
  value <- o .: "value"
  case kind of
    -- A Number, because the smallest Int is written as the negation of 2147483648.
    "IntLiteral" -> IntLit <<< toStringWith (fixed 0) <$> decodeJson value
    "BooleanLiteral" -> BoolLit <$> decodeJson value
    "CharLiteral" -> pure (maybe (OtherLit "a Char that isn't valid Unicode") CharLit (toString value))
    "StringLiteral" -> pure (maybe (OtherLit "a String that isn't valid Unicode") StringLit (toString value))
    "ArrayLiteral" -> ArrayLit <$> (traverse item =<< decodeJson value)
    "ObjectLiteral" -> RecordLit <$> (traverse (decodeField item) =<< decodeJson value)
    "NumberLiteral" -> NumberLit <<< Number.toString <$> decodeJson value
    _ -> pure (OtherLit kind)

decodeField :: forall a. Decode a -> Decode (Tuple String a)
decodeField item json = do
  Tuple label value <- decodeJson json
  Tuple label <$> item value

decodeBinder :: Decode Binder
decodeBinder json = do
  o <- decodeJson json
  kind <- o .: "binderType"
  case kind of
    "NullBinder" -> pure NullBinder
    "VarBinder" -> VarBinder <$> o .: "identifier"
    "NamedBinder" -> NamedBinder <$> o .: "identifier" <*> (decodeBinder =<< o .: "binder")
    "LiteralBinder" -> LitBinder <$> (decodeLiteral decodeBinder =<< o .: "literal")
    "ConstructorBinder" -> do
      QName _ typeName <- decodeQName =<< o .: "typeName"
      ctor <- decodeQName =<< o .: "constructorName"
      args <- traverse decodeBinder =<< o .: "binders"
      pure (CtorBinder ctor typeName args)
    _ -> Left (TypeMismatch ("binderType " <> kind))

decodeExpr :: Decode Expr
decodeExpr json = do
  o <- decodeJson json
  pos <- decodePos o
  kind <- o .: "type"
  case kind of
    "Var" -> do
      value <- o .: "value"
      ident <- value .: "identifier"
      home <- value .:? "moduleName"
      case home of
        Nothing -> pure (Local pos ident)
        Just m -> do
          name <- moduleName m
          pure (Global pos (QName name ident))
    "Literal" -> Lit pos <$> (decodeLiteral decodeExpr =<< o .: "value")
    "App" -> do
      meta <- metaType o
      f <- decodeExpr =<< o .: "abstraction"
      a <- decodeExpr =<< o .: "argument"
      pure (App pos (meta == Just "IsSyntheticApp") f a)
    "Abs" -> Abs pos <$> o .: "argument" <*> (decodeExpr =<< o .: "body")
    "Let" -> do
      groups <- traverse decodeGroup =<< o .: "binds"
      Let pos groups <$> (decodeExpr =<< o .: "expression")
    "Case" -> do
      scrutinees <- traverse decodeExpr =<< o .: "caseExpressions"
      Case pos scrutinees <$> (traverse decodeAlt =<< o .: "caseAlternatives")
    "Accessor" -> Accessor pos <$> o .: "fieldName" <*> (decodeExpr =<< o .: "expression")
    "ObjectUpdate" -> do
      e <- decodeExpr =<< o .: "expression"
      Update pos e <$> (traverse (decodeField decodeExpr) =<< o .: "updates")
    "Constructor" -> Constructor pos <$> o .: "typeName" <*> o .: "constructorName"
    _ -> Left (TypeMismatch ("expression type " <> kind))

decodeAlt :: Decode Alt
decodeAlt json = do
  o <- decodeJson json
  binders <- traverse decodeBinder =<< o .: "binders"
  guarded <- o .: "isGuarded"
  body <-
    if guarded then Guarded <$> (traverse decodeGuard =<< o .: "expressions")
    else Plain <$> (decodeExpr =<< o .: "expression")
  pure { binders, body }
  where
  decodeGuard g = do
    o <- decodeJson g
    guard <- decodeExpr =<< o .: "guard"
    expr <- decodeExpr =<< o .: "expression"
    pure { guard, expr }
