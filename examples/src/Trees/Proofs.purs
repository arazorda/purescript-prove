module Trees.Proofs where

import Prelude

import Proof (Theorem, by, qed, theorem, (===))
import Trees (Chain, Forest(..), Tree(..), labelOf, mapForest, mapTree, relabel, size, sizes)

mapKeepsSize :: forall a b. (a -> b) -> Tree a -> Theorem
mapKeepsSize f tree = theorem (size (mapTree f tree) === size tree) case tree of
  Node _ kids -> by [ mapKeepsSizes f kids ]

mapKeepsSizes :: forall a b. (a -> b) -> Forest a -> Theorem
mapKeepsSizes f forest = theorem (sizes (mapForest f forest) === sizes forest) case forest of
  Empty -> qed
  Grow tree rest -> by [ mapKeepsSize f tree, mapKeepsSizes f rest ]

relabelled :: Int -> Chain -> Theorem
relabelled n chain = theorem (labelOf (relabel n chain) === n) qed
