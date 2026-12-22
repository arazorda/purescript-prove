-- | The types of a module's definitions, which CoreFn leaves out.
module PursProve.Docs where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (class DecodeJson, JsonDecodeError(TypeMismatch), decodeJson, (.:), (.:?))
import Data.Array (filter)
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), joinWith, stripPrefix, stripSuffix)
import Data.Traversable (for, traverse)
import Data.Tuple (Tuple(..), fst)
import Foreign.Object (Object)
import PursProve.CoreFn (QName(..), decodePos)

data Ty
  = TVar String
  | TCon QName
  | TApp Ty Ty
  | TForAll String Ty
  | TConstrained ClassUse Ty
  | TRowCons String Ty Ty
  | TRowEmpty
  | TOther String

derive instance Eq Ty

type ClassUse = { class_ :: QName, args :: Array Ty }

-- | Foreign types look like data types without constructors. There is only a kind when
-- | some parameter isn't a plain type.
type DataDecl =
  { params :: Array String
  , kind :: Maybe Ty
  , newtype_ :: Boolean
  , ctors :: Array { name :: String, args :: Array Ty }
  }

type SynonymDecl = { params :: Array String, body :: Ty }

type ClassDecl =
  { params :: Array String
  , kind :: Maybe Ty
  , supers :: Array ClassUse
  , members :: Array (Tuple String Ty)
  }

-- | Docs don't say what the compiler calls an unnamed instance, only where it is.
data InstanceName = Title String | At Int Int

derive instance Eq InstanceName
derive instance Ord InstanceName

type InstanceDecl = { deps :: Array ClassUse, head :: Ty }

type Docs =
  { datas :: Map String DataDecl
  , synonyms :: Map String SynonymDecl
  , classes :: Map String ClassDecl
  , instances :: Map InstanceName InstanceDecl
  -- | Type operators.
  , operators :: Map String QName
  , values :: Map String Ty
  }

decodeDocs :: Json -> Either JsonDecodeError Docs
decodeDocs json = do
  o <- decodeJson json
  declarations :: Array (Object Json) <- o .: "declarations"
  all <- traverse decodeDecl declarations
  pure
    { datas: Map.unions (map _.datas all)
    , synonyms: Map.unions (map _.synonyms all)
    , classes: Map.unions (map _.classes all)
    , instances: Map.unions (map _.instances all)
    , operators: Map.unions (map _.operators all)
    , values: Map.unions (map _.values all)
    }

decodeDecl :: Object Json -> Either JsonDecodeError Docs
decodeDecl o = do
  title <- o .: "title"
  info <- o .: "info"
  declType <- info .: "declType"
  listed :: Array (Object Json) <- o .: "children"
  children <- traverse child listed
  signature <- o .:? "kind"
  kind <- traverse (\(k :: Object Json) -> k .: "kind") signature
  instances <- traverse instance_ (filter (\c -> c.kind == "instance") children)
  let found = none { instances = Map.fromFoldable instances }
  case declType of
    "data" -> do
      params <- names =<< info .: "typeArguments"
      newtype_ <- (_ == "newtype") <$> info .: "dataDeclType"
      ctors <- for (filter (\c -> c.kind == "dataConstructor") children) \c -> { name: c.title, args: _ } <$> c.info .: "arguments"
      pure found { datas = Map.singleton title { params, kind, newtype_, ctors } }
    "typeSynonym" -> do
      params <- names =<< info .: "arguments"
      body <- info .: "type"
      pure found { synonyms = Map.singleton title { params, body } }
    "typeClass" -> do
      params <- names =<< info .: "arguments"
      supers <- traverse classUse =<< info .: "superclasses"
      members <- for (filter (\c -> c.kind == "typeClassMember") children) \c -> Tuple c.title <$> c.info .: "type"
      pure found { classes = Map.singleton title { params, kind, supers, members } }
    "value" -> (\t -> found { values = Map.singleton title t }) <$> info .: "type"
    "alias" -> do
      Tuple home target <- info .: "alias"
      -- The compiler has resolved the operators of values.
      pure case (_ .: "Left") =<< decodeJson target, stripSuffix (Pattern ")") =<< stripPrefix (Pattern "type (") title of
        Right name, Just operator -> found { operators = Map.singleton operator (qualify home name) }
        _, _ -> found
    _ -> pure found
  where
  none = { datas: Map.empty, synonyms: Map.empty, classes: Map.empty, instances: Map.empty, operators: Map.empty, values: Map.empty }
  names params = pure (map fst (params :: Array (Tuple String Json)))
  child c = do
    info <- c .: "info"
    { title: _, kind: _, pos: _, info } <$> c .: "title" <*> info .: "declType" <*> decodePos c
  instance_ c = do
    deps <- traverse classUse =<< c.info .: "dependencies"
    head <- c.info .: "type"
    pure (Tuple (if c.title == "<anonymous>" then At c.pos.line c.pos.column else Title c.title) { deps, head })

-- | Starts the names of the copies of modules that say everything about them.
openPrefix :: String
openPrefix = "PursProveOpen."

qualify :: Array String -> String -> QName
qualify home name = QName (fromMaybe full (stripPrefix (Pattern openPrefix) full)) name
  where
  full = joinWith "." home

classUse :: Object Json -> Either JsonDecodeError ClassUse
classUse o = do
  Tuple home name <- o .: "constraintClass"
  { class_: qualify home name, args: _ } <$> o .: "constraintArgs"

instance DecodeJson Ty where
  decodeJson json = do
    o <- decodeJson json
    tag <- o .: "tag"
    case tag of
      "TypeVar" -> TVar <$> o .: "contents"
      "TypeConstructor" -> constructor o
      "TypeOp" -> constructor o
      "TypeApp" -> (\(Tuple f a) -> TApp f a) <$> o .: "contents"
      "ParensInType" -> o .: "contents"
      "KindedType" -> (\(Tuple t (_ :: Json)) -> t) <$> o .: "contents"
      "BinaryNoParensType" -> o .: "contents" >>= case _ of
        [ op, a, b ] -> Right (TApp (TApp op a) b)
        _ -> Left (TypeMismatch tag)
      "ForAll" -> do
        c <- o .: "contents"
        TForAll <$> c .: "identifier" <*> c .: "type"
      "ConstrainedType" -> do
        Tuple c t <- o .: "contents"
        TConstrained <$> classUse c <@> t
      "RCons" -> o .: "contents" >>= case _ of
        [ label, t, rest ] -> TRowCons <$> decodeJson label <*> decodeJson t <*> decodeJson rest
        _ -> Left (TypeMismatch tag)
      "REmpty" -> pure TRowEmpty
      _ -> pure (TOther tag)
    where
    constructor o = (\(Tuple home name) -> TCon (qualify home name)) <$> o .: "contents"
