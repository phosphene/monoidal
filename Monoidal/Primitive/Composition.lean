import Monoidal.Primitive.Quiver

universe v u

/-!
# Monoidal.Primitive.Composition (Arrow Chaining / Composition Operation)

## Mathematical Specification
A composition structure on a quiver `Obj` provides a binary operation:
  `comp : (X ⟶ Y) → (Y ⟶ Z) → (X ⟶ Z)`

Written diagrammatically as `f ≫ g` (first `f`, then `g`).
This provides the pure operational capability to chain directed steps,
without imposing associativity or identity laws.
-/

namespace Monoidal.Primitive

/-- The operational data of morphism composition on a quiver. -/
class HasComp (Obj : Type u) [Quiver.{v} Obj] where
  comp : {X Y Z : Obj} → (Quiver.Hom X Y) → (Quiver.Hom Y Z) → (Quiver.Hom X Z)

scoped infixr:80 " ≫ " => HasComp.comp

end Monoidal.Primitive
