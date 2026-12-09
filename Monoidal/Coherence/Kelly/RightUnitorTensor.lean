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
# Monoidal.Coherence.Kelly.RightUnitorTensor (Kelly 1964: `α_{a,b,I} ≫ ρ_{a⊗b} = 𝟙 a ⊗ ρ_b`)

Proves Mac Lane CWM VII.1 Eq. (9b) directly from Pentagon and Triangle in any `MonoidalCategory`.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- Kelly (1964): `α_{a, b, I} ≫ ρ_{a ⊗ b} = 𝟙 a ⊗ ρ_b` in any monoidal category. -/
theorem kelly_right_unitor_tensor {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (a b : B) :
    (HasAssociator.associator a b 𝟙_M).hom ≫ (HasUnitors.rightUnitor (a ⊗ b)).hom =
    (𝟙 a ⊗_hom (HasUnitors.rightUnitor b).hom) := by
  apply cancel_tensor_right_unit
  have hPent := congrArg (fun k => k ≫ ((HasUnitors.rightUnitor (a ⊗ b)).hom ⊗_hom 𝟙 (𝟙_M : B)))
    (HasPentagon.pentagon a b (𝟙_M : B) (𝟙_M : B))
  have hLHS :
      ((HasAssociator.associator a b (𝟙_M ⊗ 𝟙_M)).hom ≫ (HasAssociator.associator (a ⊗ b) 𝟙_M 𝟙_M).hom) ≫
      ((HasUnitors.rightUnitor (a ⊗ b)).hom ⊗_hom 𝟙 𝟙_M) =
      (𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
      ((HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
        ((𝟙 a ⊗_hom (HasUnitors.rightUnitor b).hom) ⊗_hom 𝟙 𝟙_M)) := by
    rw [IsAssociative.assoc, HasTriangle.triangle (a ⊗ b) 𝟙_M]
    have hNat1 := HasAssociator.naturality (𝟙 a) (𝟙 b) (HasUnitors.leftUnitor (𝟙_M : B)).hom
    rw [tensor_id a b] at hNat1
    rw [← hNat1, ← HasTriangle.triangle b 𝟙_M]
    have hNat2 := HasAssociator.naturality (𝟙 a) (HasUnitors.rightUnitor b).hom (𝟙 (𝟙_M : B))
    calc (𝟙 a ⊗_hom ((HasAssociator.associator b 𝟙_M 𝟙_M).hom ≫ ((HasUnitors.rightUnitor b).hom ⊗_hom 𝟙 𝟙_M))) ≫
          (HasAssociator.associator a b 𝟙_M).hom
        = ((𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
           (𝟙 a ⊗_hom ((HasUnitors.rightUnitor b).hom ⊗_hom 𝟙 𝟙_M))) ≫
          (HasAssociator.associator a b 𝟙_M).hom := by
            rw [← tensor_comp, IsLeftUnital.id_comp]
      _ = (𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
          ((𝟙 a ⊗_hom ((HasUnitors.rightUnitor b).hom ⊗_hom 𝟙 𝟙_M)) ≫
           (HasAssociator.associator a b 𝟙_M).hom) := IsAssociative.assoc _ _ _
      _ = (𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
          ((HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
           ((𝟙 a ⊗_hom (HasUnitors.rightUnitor b).hom) ⊗_hom 𝟙 𝟙_M)) := by rw [hNat2]
  have hRHS :
      ((𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
       (HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
       ((HasAssociator.associator a b 𝟙_M).hom ⊗_hom 𝟙 𝟙_M)) ≫
      ((HasUnitors.rightUnitor (a ⊗ b)).hom ⊗_hom 𝟙 𝟙_M) =
      (𝟙 a ⊗_hom (HasAssociator.associator b 𝟙_M 𝟙_M).hom) ≫
      ((HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
       (((HasAssociator.associator a b 𝟙_M).hom ≫ (HasUnitors.rightUnitor (a ⊗ b)).hom) ⊗_hom 𝟙 𝟙_M)) := by
    tensor_norm
  rw [hLHS, hRHS] at hPent
  let e1 := tensorIso (Iso.refl a) (HasAssociator.associator b (𝟙_M : B) 𝟙_M)
  have hStep1 :
      (HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
        ((𝟙 a ⊗_hom (HasUnitors.rightUnitor b).hom) ⊗_hom 𝟙 𝟙_M) =
      (HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M).hom ≫
        (((HasAssociator.associator a b 𝟙_M).hom ≫ (HasUnitors.rightUnitor (a ⊗ b)).hom) ⊗_hom 𝟙 𝟙_M) :=
    Iso.cancel_left e1 hPent
  exact (Iso.cancel_left (HasAssociator.associator a (b ⊗ 𝟙_M) 𝟙_M) hStep1).symm

end Monoidal.Coherence
