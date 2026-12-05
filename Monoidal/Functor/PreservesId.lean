import Monoidal.Primitive
import Monoidal.Functor.ArrowMap

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Functor.PreservesId (Identity Preservation Law)

## Mathematical Specification
For a prefunctor `F : Prefunctor C D` between structures with distinguished identities (`HasId`),
identity preservation asserts:
  `F.map (𝟙 X) = 𝟙 (F.obj X)`

Crucially, this property is logically independent from composition preservation.
A mapping can preserve identities while failing to preserve composition (and vice-versa).
-/

namespace Monoidal.Functor

open Monoidal.Primitive

/-- The property that a prefunctor preserves identity morphisms. -/
class PreservesId {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D]
    (F : Prefunctor C D) : Prop where
  map_id : ∀ (X : C), F.map (𝟙 X) = 𝟙 (F.obj X)

end Monoidal.Functor
