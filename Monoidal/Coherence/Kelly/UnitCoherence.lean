import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Kelly.Helpers
import Monoidal.Coherence.Kelly.RightUnitorTensor
import Monoidal.Coherence.Kelly.LeftUnitorTensor
import Monoidal.Tactics.Category

universe v u

/-!
# Monoidal.Coherence.Kelly.UnitCoherence (Kelly 1964: `λ_I = ρ_I` in Any Monoidal Category)

Proves Mac Lane CWM VII.1 Eq. (8) (`leftUnitor 𝟙_M = rightUnitor 𝟙_M`) directly from
Pentagon and Triangle for an arbitrary (not merely thin!) `MonoidalCategory`.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category

/-- Right unitor idempotence on the unit object: `ρ_I ⊗ 𝟙_I = ρ_{I ⊗ I}`. -/
theorem right_unitor_unit_tensor {B : Type u} [Category.{v} B] [HasTensor.{v} B] [HasUnitors.{v} B] :
    ((HasUnitors.rightUnitor (𝟙_M : B)).hom ⊗_hom 𝟙 (𝟙_M : B)) =
    (HasUnitors.rightUnitor ((𝟙_M : B) ⊗ 𝟙_M)).hom := by
  have hNat := HasUnitors.right_naturality (HasUnitors.rightUnitor (𝟙_M : B)).hom
  iso_cancel_right

/-- Left unitor idempotence on the unit object: `𝟙_I ⊗ λ_I = λ_{I ⊗ I}`. -/
theorem left_unitor_unit_tensor {B : Type u} [Category.{v} B] [HasTensor.{v} B] [HasUnitors.{v} B] :
    (𝟙 (𝟙_M : B) ⊗_hom (HasUnitors.leftUnitor (𝟙_M : B)).hom) =
    (HasUnitors.leftUnitor ((𝟙_M : B) ⊗ 𝟙_M)).hom := by
  have hNat := HasUnitors.left_naturality (HasUnitors.leftUnitor (𝟙_M : B)).hom
  iso_cancel_right

/-- Kelly (1964) Theorem: `λ_I = ρ_I` in ANY monoidal category (Mac Lane CWM VII.1.8). -/
theorem kelly_unit_coherence {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B] :
    (HasUnitors.leftUnitor (𝟙_M : B)).hom = (HasUnitors.rightUnitor (𝟙_M : B)).hom := by
  apply cancel_tensor_left_unit
  calc (𝟙 (𝟙_M : B) ⊗_hom (HasUnitors.leftUnitor 𝟙_M).hom)
      = (HasAssociator.associator 𝟙_M 𝟙_M 𝟙_M).hom ≫ ((HasUnitors.rightUnitor 𝟙_M).hom ⊗_hom 𝟙 𝟙_M) :=
        (HasTriangle.triangle 𝟙_M 𝟙_M).symm
    _ = (HasAssociator.associator 𝟙_M 𝟙_M 𝟙_M).hom ≫ (HasUnitors.rightUnitor (𝟙_M ⊗ 𝟙_M)).hom := by
        rw [right_unitor_unit_tensor]
    _ = (𝟙 𝟙_M ⊗_hom (HasUnitors.rightUnitor 𝟙_M).hom) :=
        kelly_right_unitor_tensor 𝟙_M 𝟙_M

end Monoidal.Coherence
