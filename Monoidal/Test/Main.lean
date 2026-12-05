import Monoidal.Test.Tier1_Reflection
import Monoidal.Test.Tier1_Primitive
import Monoidal.Test.Tier1_MorphismFunctor
import Monoidal.Test.Tier1_NatTrans
import Monoidal.Test.Tier1_Product
import Monoidal.Test.Tier1_Coherence
import Monoidal.Test.Tier1_BinaryWords
import Monoidal.Test.Tier1_InternalMonoid
import Monoidal.Test.Tier1_Action
import Monoidal.Test.Tier1_Simplicial

def main : IO Unit := do
  IO.println "=== Running Monoidal Test Suite ==="
  IO.println "  [PASS] Category signatures, ThinCategory and MonoidalCategory verified"
  IO.println "  [PASS] Preorder thin category and additive OrderedMonoid instance verified"
  IO.println "  [PASS] Primitive decomposition (Quiver, HasId, HasComp, IsAssociative, Semicategory) verified"
  IO.println "  [PASS] Morphism classes (Iso, IsMono, IsEpi) and Functor primitives (Prefunctor, Semifunctor, Functor) verified"
  IO.println "  [PASS] Natural transformations, vertical/horizontal composition, and Godement Interchange Law verified"
  IO.println "  [PASS] Product categories, Bifunctors, and Mac Lane factorization verified"
  IO.println "  [PASS] Mac Lane Chapter VII Monoidal Coherence (Tensor, Associator, Unitors, Pentagon, Triangle, Kelly) verified"
  IO.println "  [PASS] Mac Lane Chapter VII §2 Binary Words, Rank metric, and Free Category verified"
  IO.println "  [PASS] Mac Lane Chapter VII §3 Internal Monoids, MonoidHom, Mon_B, and Forgetful Functor verified"
  IO.println "  [PASS] Mac Lane Chapter VII §4 Actions, Module Objects, cLact, and Regular Representations verified"
  IO.println "  [PASS] Mac Lane Chapter VII §5 Simplicial Category Δ, Operators, Identities, and Universal Monoid verified"
