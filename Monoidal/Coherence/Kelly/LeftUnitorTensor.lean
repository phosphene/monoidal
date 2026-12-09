import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Kelly.Helpers
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.Kelly.LeftUnitorTensor (Kelly 1964: `α_{I,b,c} ≫ (λ_b ⊗ 𝟙 c) = λ_{b⊗c}`)

Proves Mac Lane CWM VII.1 Eq. (9a) directly from Pentagon and Triangle in any `MonoidalCategory`.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- Kelly (1964): `α_{I, b, c} ≫ (λ_b ⊗ 𝟙 c) = λ_{b ⊗ c}` in any monoidal category. -/
theorem kelly_left_unitor_tensor {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (b c : B) :
    (HasAssociator.associator 𝟙_M b c).hom ≫ ((HasUnitors.leftUnitor b).hom ⊗_hom 𝟙 c) =
    (HasUnitors.leftUnitor (b ⊗ c)).hom := by
  apply cancel_tensor_left_unit
  have hPent := congrArg (fun k => k ≫ (((HasUnitors.rightUnitor (𝟙_M : B)).hom ⊗_hom 𝟙 b) ⊗_hom 𝟙 c))
    (HasPentagon.pentagon (𝟙_M : B) (𝟙_M : B) b c)
  have hLHS :
      ((HasAssociator.associator 𝟙_M 𝟙_M (b ⊗ c)).hom ≫ (HasAssociator.associator (𝟙_M ⊗ 𝟙_M) b c).hom) ≫
      (((HasUnitors.rightUnitor 𝟙_M).hom ⊗_hom 𝟙 b) ⊗_hom 𝟙 c) =
      (𝟙 𝟙_M ⊗_hom (HasUnitors.leftUnitor (b ⊗ c)).hom) ≫ (HasAssociator.associator 𝟙_M b c).hom := by
    have hNat := HasAssociator.naturality (HasUnitors.rightUnitor (𝟙_M : B)).hom (𝟙 b) (𝟙 c)
    rw [tensor_id b c] at hNat
    rw [IsAssociative.assoc, ← hNat, ← IsAssociative.assoc, HasTriangle.triangle 𝟙_M (b ⊗ c)]
  have hRHS :
      ((𝟙 𝟙_M ⊗_hom (HasAssociator.associator 𝟙_M b c).hom) ≫
       (HasAssociator.associator 𝟙_M (𝟙_M ⊗ b) c).hom ≫
       ((HasAssociator.associator 𝟙_M 𝟙_M b).hom ⊗_hom 𝟙 c)) ≫
      (((HasUnitors.rightUnitor 𝟙_M).hom ⊗_hom 𝟙 b) ⊗_hom 𝟙 c) =
      (𝟙 𝟙_M ⊗_hom ((HasAssociator.associator 𝟙_M b c).hom ≫ ((HasUnitors.leftUnitor b).hom ⊗_hom 𝟙 c))) ≫
      (HasAssociator.associator 𝟙_M b c).hom := by
    have hNat := HasAssociator.naturality (𝟙 (𝟙_M : B)) (HasUnitors.leftUnitor b).hom (𝟙 c)
    calc ((𝟙 𝟙_M ⊗_hom (HasAssociator.associator 𝟙_M b c).hom) ≫
          (HasAssociator.associator 𝟙_M (𝟙_M ⊗ b) c).hom ≫
          ((HasAssociator.associator 𝟙_M 𝟙_M b).hom ⊗_hom 𝟙 c)) ≫
          (((HasUnitors.rightUnitor 𝟙_M).hom ⊗_hom 𝟙 b) ⊗_hom 𝟙 c)
        = (𝟙 𝟙_M ⊗_hom (HasAssociator.associator 𝟙_M b c).hom) ≫
          (HasAssociator.associator 𝟙_M (𝟙_M ⊗ b) c).hom ≫
          (((HasAssociator.associator 𝟙_M 𝟙_M b).hom ≫ ((HasUnitors.rightUnitor 𝟙_M).hom ⊗_hom 𝟙 b)) ⊗_hom 𝟙 c) := by
            tensor_norm
      _ = (𝟙 𝟙_M ⊗_hom (HasAssociator.associator 𝟙_M b c).hom) ≫
          ((HasAssociator.associator 𝟙_M (𝟙_M ⊗ b) c).hom ≫
           ((𝟙 𝟙_M ⊗_hom (HasUnitors.leftUnitor b).hom) ⊗_hom 𝟙 c)) := by
            rw [HasTriangle.triangle 𝟙_M b]
      _ = (𝟙 𝟙_M ⊗_hom (HasAssociator.associator 𝟙_M b c).hom) ≫
          ((𝟙 𝟙_M ⊗_hom ((HasUnitors.leftUnitor b).hom ⊗_hom 𝟙 c)) ≫
           (HasAssociator.associator 𝟙_M b c).hom) := by rw [← hNat]
      _ = (𝟙 𝟙_M ⊗_hom ((HasAssociator.associator 𝟙_M b c).hom ≫ ((HasUnitors.leftUnitor b).hom ⊗_hom 𝟙 c))) ≫
          (HasAssociator.associator 𝟙_M b c).hom := by tensor_norm
  rw [hLHS, hRHS] at hPent
  exact (Iso.cancel_right (HasAssociator.associator (𝟙_M : B) b c) hPent).symm

end Monoidal.Coherence
