import Monoidal.Primitive
import Monoidal.Functor.ObjectMap

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Functor.ArrowMap (Arrow / Morphism Assignment Component)

## Mathematical Specification
A morphism of quivers (or prefunctor) consists of an object assignment `obj : C → D`
along with an arrow assignment:
  `map : (X ⟶ Y) → (obj X ⟶ obj Y)`

This carries zero requirements regarding identity preservation or composition preservation.
-/

namespace Monoidal.Functor

open Monoidal.Primitive

/-- Prefunctor / quiver morphism data: object map plus arrow map. -/
structure Prefunctor (C : Type u₁) [Quiver.{v₁} C] (D : Type u₂) [Quiver.{v₂} D] where
  obj : C → D
  map : {X Y : C} → (X ⟶ Y) → (obj X ⟶ obj Y)

end Monoidal.Functor
