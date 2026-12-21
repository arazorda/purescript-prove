-- | The types of a module's definitions, which CoreFn leaves out.
module PursProve.Docs
  ( ClassUse
  , DataDecl
  , ClassDecl
  , InstanceDecl
  , Docs
  , SynonymDecl
  , Ty(..)
  , decodeDocs
  , instanceAt
  , openPrefix
  ) where

import Prelude

import Data.Argonaut.Core (Json)
import Data.Argonaut.Decode (JsonDecodeError(..), decodeJson, (.:), (.:?))
import Data.Array as Array
import Data.Either (Either(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..), fromMaybe)
import Data.String (Pattern(..), joinWith, stripPrefix, stripSuffix)
import Data.Traversable (traverse)
import Data.Tuple (Tuple(..), fst)
import Foreign.Object (Object)
import PursProve.CoreFn (Pos, QName(..), decodeSpan)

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

-- | Foreign types look like data types without constructors.
type DataDecl =
  { params :: Array String
  , kind :: Maybe Ty
  , newtype_ :: Boolean
  , ctors :: Array { name :: String, args :: Array Ty }
  }

type SynonymDecl = { params :: Array String, body :: Ty }

type ClassDecl =
  { params :: Array String
  , supers :: Array ClassUse
  , members :: Array { name :: String, type_ :: Ty }
  }

type InstanceDecl = { deps :: Array ClassUse, head :: Ty }

-- | Docs don't say what the compiler calls an unnamed instance, only where it is.
instanceAt :: Pos -> String
instanceAt pos = "@" <> show pos.line <> ":" <> show pos.column

type Docs =
  { datas :: Map String DataDecl
  , synonyms :: Map String SynonymDecl
  , classes :: Map String ClassDecl
  , instances :: Map String InstanceDecl
  -- | Type operators.
  , operators :: Map String QName
  , values :: Map String Ty
  }

type Decode a = Json -> Either JsonDecodeError a

data Decl
  = Data DataDecl
  | Synonym SynonymDecl
  | Class ClassDecl
  | Operator QName
  | Value Ty
  | Ignored

decodeDocs :: Decode Docs
decodeDocs json = do
  o <- decodeJson json
  decls <- traverse decodeDecl =<< o .: "declarations"
  let
    pick :: forall a. (Decl -> Maybe a) -> Map String a
    pick f = Map.fromFoldable (Array.mapMaybe (\d -> Tuple d.title <$> f d.decl) decls)
  pure
    { datas: pick case _ of
        Data d -> Just d
        _ -> Nothing
    , synonyms: pick case _ of
        Synonym s -> Just s
        _ -> Nothing
    , classes: pick case _ of
        Class c -> Just c
        _ -> Nothing
    , values: pick case _ of
        Value t -> Just t
        _ -> Nothing
    , operators: Map.fromFoldable $ decls # Array.mapMaybe \d -> case d.decl of
        -- These are titled `type (~>)`.
        Operator name -> flip Tuple name <$> (stripSuffix (Pattern ")") =<< stripPrefix (Pattern "type (") d.title)
        _ -> Nothing
    , instances: Map.fromFoldable (Array.concatMap _.instances decls)
    }

-- | Value operators don't matter here, because the compiler has resolved those.
decodeOperator :: Decode Decl
decodeOperator json = case decodeJson json of
  Right (Tuple home (target :: Object Json)) | Right name <- target .: "Left" -> pure (Operator (qualify home name))
  _ -> pure Ignored

type Child = { title :: String, pos :: Pos, kind :: String, info :: Object Json }

decodeDecl :: Decode { title :: String, decl :: Decl, instances :: Array (Tuple String InstanceDecl) }
decodeDecl json = do
  o <- decodeJson json
  title <- o .: "title"
  info <- o .: "info"
  kind <- info .: "declType"
  children <- traverse decodeChild =<< o .: "children"
  decl <- case kind of
    "data" -> do
      params <- decodeParams info "typeArguments"
      declared <- info .: "dataDeclType"
      ctors <- traverse
        (\c -> { name: c.title, args: _ } <$> (traverse decodeType =<< c.info .: "arguments"))
        (Array.filter (\c -> c.kind == "dataConstructor") children)
      signature <- o .:? "kind"
      declaredKind <- traverse (\(k :: Object Json) -> decodeType =<< k .: "kind") (join signature)
      pure (Data { params, kind: declaredKind, newtype_: declared == "newtype", ctors })
    "typeSynonym" -> do
      params <- decodeParams info "arguments"
      Synonym <<< { params, body: _ } <$> (decodeType =<< info .: "type")
    "typeClass" -> do
      params <- decodeParams info "arguments"
      supers <- traverse decodeClassUse =<< info .: "superclasses"
      members <- traverse
        (\c -> { name: c.title, type_: _ } <$> (decodeType =<< c.info .: "type"))
        (Array.filter (\c -> c.kind == "typeClassMember") children)
      pure (Class { params, supers, members })
    "value" -> Value <$> (decodeType =<< info .: "type")
    "alias" -> decodeOperator =<< info .: "alias"
    _ -> pure Ignored
  instances <- traverse
    ( \c -> do
        deps <- traverse decodeClassUse =<< c.info .: "dependencies"
        head <- decodeType =<< c.info .: "type"
        pure (Tuple (if c.title == "<anonymous>" then instanceAt c.pos else c.title) { deps, head })
    )
    (Array.filter (\c -> c.kind == "instance") children)
  pure { title, decl, instances }

decodeChild :: Decode Child
decodeChild json = do
  o <- decodeJson json
  title <- o .: "title"
  pos <- decodeSpan o
  info <- o .: "info"
  kind <- info .: "declType"
  pure { title, pos, kind, info }

decodeParams :: Object Json -> String -> Either JsonDecodeError (Array String)
decodeParams info field = do
  params <- info .: field
  pure (map fst (params :: Array (Tuple String Json)))

-- | Starts the names of the copies of modules that `PursProve.Open` makes.
openPrefix :: String
openPrefix = "PursProveOpen."

decodeName :: Decode QName
decodeName json = do
  Tuple home name <- decodeJson json
  pure (qualify home name)

qualify :: Array String -> String -> QName
qualify home name = QName (fromMaybe full (stripPrefix (Pattern openPrefix) full)) name
  where
  full = joinWith "." home

decodeClassUse :: Decode ClassUse
decodeClassUse json = do
  o <- decodeJson json
  class_ <- decodeName =<< o .: "constraintClass"
  args <- traverse decodeType =<< o .: "constraintArgs"
  pure { class_, args }

decodeType :: Decode Ty
decodeType json = do
  o <- decodeJson json
  tag <- o .: "tag"
  case tag of
    "TypeVar" -> TVar <$> o .: "contents"
    "TypeConstructor" -> TCon <$> (decodeName =<< o .: "contents")
    "TypeApp" -> do
      Tuple f a <- o .: "contents"
      TApp <$> decodeType f <*> decodeType a
    "ParensInType" -> decodeType =<< o .: "contents"
    "TypeOp" -> TCon <$> (decodeName =<< o .: "contents")
    "BinaryNoParensType" -> do
      contents <- o .: "contents"
      case contents of
        [ op, a, b ] -> (\f x y -> TApp (TApp f x) y) <$> decodeType op <*> decodeType a <*> decodeType b
        _ -> Left (TypeMismatch "BinaryNoParensType")
    "KindedType" -> do
      Tuple t (_ :: Json) <- o .: "contents"
      decodeType t
    "ForAll" -> do
      c <- o .: "contents"
      TForAll <$> c .: "identifier" <*> (decodeType =<< c .: "type")
    "ConstrainedType" -> do
      Tuple c t <- o .: "contents"
      TConstrained <$> decodeClassUse c <*> decodeType t
    "RCons" -> do
      contents <- o .: "contents"
      case contents of
        [ label, t, rest ] -> TRowCons <$> decodeJson label <*> decodeType t <*> decodeType rest
        _ -> Left (TypeMismatch "RCons")
    "REmpty" -> pure TRowEmpty
    _ -> pure (TOther tag)
