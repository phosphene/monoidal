import Monoidal.Primitive
import Monoidal.Functor.ArrowMap

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Functor.PreservesComp (Composition Preservation Law)

## Mathematical Specification
For a prefunctor `F : Prefunctor C D` between structures with composition (`HasComp`),
composition preservation asserts:
  `F.map (f ≫ g) = F.map f ≫ F.map g`

A prefunctor satisfying this law is a **semifunctor** (morphism of semicategories).
It does not require identities to exist in either domain or codomain.
-/

namespace Monoidal.Functor

open Monoidal.Primitive

/-- The property that a prefunctor preserves morphism composition. -/
class PreservesComp {C : Type u₁} [Quiver.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasComp.{v₂} D]
    (F : Prefunctor C D) : Prop where
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    F.map (f ≫ g) = F.map f ≫ F.map g

/-- A semifunctor: a prefunctor preserving composition between semicategories. -/
structure Semifunctor (C : Type u₁) [Quiver.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasComp.{v₂} D] extends Prefunctor C D where
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) = map f ≫ map g

instance {C : Type u₁} [Quiver.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasComp.{v₂} D]
    (F : Semifunctor C D) : PreservesComp F.toPrefunctor where
  map_comp := F.map_comp

end Monoidal.Functor
