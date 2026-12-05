import Monoidal.Primitive.Quiver
import Monoidal.Primitive.Composition

universe v u

/-!
# Monoidal.Primitive.Associativity (Associativity of Composition)

## Mathematical Specification
On a quiver with composition, associativity asserts that chaining paths
is path-independent with respect to grouping:
  `(f ≫ g) ≫ h = f ≫ (g ≫ h)`

This is the central coherence law separating arbitrary directed state machines
from semicategories and associative rewriting systems.
-/

namespace Monoidal.Primitive

/-- The property that composition is associative. -/
class IsAssociative (Obj : Type u) [Quiver.{v} Obj] [HasComp.{v} Obj] : Prop where
  assoc : ∀ {W X Y Z : Obj} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
    (f ≫ g) ≫ h = f ≫ (g ≫ h)

end Monoidal.Primitive
