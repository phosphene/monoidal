import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Category
import Monoidal.Preorder

/-!
# Monoidal (Root Library Facade)

Formalized monoidal category theory in Lean 4:
- `Monoidal.Primitive`: Atomic categorical primitives (Quiver, HasId, HasComp, IsAssociative, IsUnital, Semicategory).
- `Monoidal.Morphism`: Invertibility and cancellation (Iso, IsMono, IsEpi).
- `Monoidal.Functor`: Prefunctors, Semifunctors, Functors, and functorial composition.
- `Monoidal.NatTrans`: Natural transformations, vertical/horizontal composition, and the Godement Interchange 2-calculus.
- `Monoidal.Product`: Product categories, Bifunctors, and Mac Lane factorization.
- `Monoidal.Category`: Unified Category signatures, natural isomorphisms, and MonoidalCategory structure.
- `Monoidal.Preorder`: Thin categories, preorders, and ordered monoids.
-/
