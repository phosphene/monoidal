import Monoidal.Primitive
import Monoidal.Functor

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.NatTrans.Components (Component Assignment)

## Conceptual Genealogy
In their foundational 1945 paper *General Theory of Natural Equivalences*
(Transactions of the AMS, Vol. 58, No. 2, pp. 231–294), Samuel Eilenberg and
Saunders Mac Lane introduced the concept of a natural transformation. They noted that
before any commutativity condition (naturality) is imposed, a transformation
between two functors `F, G : C ⥤ D` is fundamentally an object-indexed family of morphisms
in the target category `D`:
  $$\alpha_X \in \text{Hom}_D(F(X), G(X)) \quad \text{for each } X \in \text{Obj}(C)$$

Eilenberg and Mac Lane famously remarked that categories were defined only to define
functors, and functors were defined only to define natural transformations.

In keeping with Phosphene atomic modularity, this file isolates the raw data of
such a component assignment without imposing the naturality square commutativity axiom.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- The raw data of an object-indexed family of morphisms between the images of two functors.
No naturality condition is required. -/
structure Components {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (F G : C ⥤ D) where
  app (X : C) : F.obj X ⟶ G.obj X

end Monoidal.NatTrans
