universe u₁ u₂

/-!
# Monoidal.Functor.ObjectMap (Object Assignment Component)

## Mathematical Specification
The 0-cell component of a functor between categories (or quivers) `C` and `D` is
a bare mapping on objects:
  `obj : C → D`

This defines how vertices are mapped without requiring arrows or algebraic properties.
-/

namespace Monoidal.Functor

/-- The 0-cell object mapping of a functor or quiver morphism. -/
structure HasObjectMap (C : Type u₁) (D : Type u₂) where
  obj : C → D

end Monoidal.Functor
