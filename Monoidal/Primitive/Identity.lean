import Monoidal.Primitive.Quiver

universe v u

/-!
# Monoidal.Primitive.Identity (Identity Loops)

## Mathematical Specification
An identity structure on a quiver `Obj` provides for each vertex `X : Obj`
a distinguished loop morphism:
  `id X : X ⟶ X`

This introduces self-reflexivity into a directed graph without requiring any
notion of composition or algebraic unitality laws.
-/

namespace Monoidal.Primitive

/-- The data of distinguished identity loops on a quiver. -/
class HasId (Obj : Type u) [Quiver.{v} Obj] where
  id : (X : Obj) → Quiver.Hom X X

scoped notation "𝟙" => HasId.id

end Monoidal.Primitive
