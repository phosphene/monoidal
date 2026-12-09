import Monoidal.Preorder.Thin
import Monoidal.Preorder.OrderedMonoid
import Monoidal.Preorder.MonoidalCategory

/-!
# Monoidal.Preorder (Root Facade for Thin Categories & Ordered Monoids)

## Mathematical Role
A thin category (preorder category) is a category where each hom-set `Hom X Y` has at most one element.
Monoidal preorders form the strict algebraic backbone of enriched category theory and resource calculi.

Re-exports decomposed Preorder micro-modules:
- `Monoidal.Preorder.Thin`: `Preorder`, `ThinHom`, `ThinCategory`.
- `Monoidal.Preorder.OrderedMonoid`: `OrderedMonoid`, tensor product `orderedMonoidTensor`.
- `Monoidal.Preorder.MonoidalCategory`: Associators, unitors, and `MonoidalCategory` instance.
-/
