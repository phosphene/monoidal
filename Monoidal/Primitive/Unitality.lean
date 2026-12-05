import Monoidal.Primitive.Quiver
import Monoidal.Primitive.Identity
import Monoidal.Primitive.Composition

universe v u

/-!
# Monoidal.Primitive.Unitality (Unitality Laws for Identities)

## Mathematical Specification
On a quiver equipped with both identity loops and composition,
unitality asserts that identity morphisms act as neutral elements for composition:
- Left identity: `𝟙 X ≫ f = f`
- Right identity: `f ≫ 𝟙 Y = f`

Crucially, these two laws are logically independent properties;
a structure can satisfy left unitality without right unitality.
-/

namespace Monoidal.Primitive

/-- The property that identity is a left neutral element for composition. -/
class IsLeftUnital (Obj : Type u) [Quiver.{v} Obj] [HasId.{v} Obj] [HasComp.{v} Obj] : Prop where
  id_comp : ∀ {X Y : Obj} (f : X ⟶ Y), 𝟙 X ≫ f = f

/-- The property that identity is a right neutral element for composition. -/
class IsRightUnital (Obj : Type u) [Quiver.{v} Obj] [HasId.{v} Obj] [HasComp.{v} Obj] : Prop where
  comp_id : ∀ {X Y : Obj} (f : X ⟶ Y), f ≫ 𝟙 Y = f

/-- Two-sided unitality combining left and right laws. -/
class IsUnital (Obj : Type u) [Quiver.{v} Obj] [HasId.{v} Obj] [HasComp.{v} Obj] : Prop
  extends IsLeftUnital.{v} Obj, IsRightUnital.{v} Obj

end Monoidal.Primitive
