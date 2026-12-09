import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Kelly
import Monoidal.Coherence.Braiding.Core
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.Braiding.LeftUnitor (`λ_a = γ_{I, a} ≫ ρ_a`)

Derives Joyal–Street's left-unitor braiding identity in ANY `BraidedMonoidalCategory`
directly from `hexagon_two`, Triangle, and Kelly's theorems.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- In any braided monoidal category, `λ_a = γ_{I, a} ≫ ρ_a` (derived from `hexagon_two` + Kelly). -/
theorem braiding_left_unitor {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hB : BraidedMonoidalCategory.{v, u} M] (a : M) :
    (HasUnitors.leftUnitor a).hom =
    (hB.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom := by
  apply cancel_tensor_left_unit
  have hHex := hB.hexagon_two (𝟙_M : M) (𝟙_M : M) a
  have hScaled :
      (hB.braiding (𝟙_M ⊗ 𝟙_M) a).hom ≫ (𝟙 a ⊗_hom (HasUnitors.rightUnitor (𝟙_M : M)).hom) =
      (HasAssociator.associator 𝟙_M 𝟙_M a).inv ≫
      (𝟙 𝟙_M ⊗_hom (hB.braiding 𝟙_M a).hom) ≫
      (HasAssociator.associator 𝟙_M a 𝟙_M).hom ≫
      ((hB.braiding 𝟙_M a).hom ⊗_hom 𝟙 𝟙_M) ≫
      (HasAssociator.associator a 𝟙_M 𝟙_M).inv ≫
      (𝟙 a ⊗_hom (HasUnitors.rightUnitor 𝟙_M).hom) := by
    have h1 := congrArg (fun k => (HasAssociator.associator (𝟙_M : M) 𝟙_M a).inv ≫ k ≫
      (HasAssociator.associator a (𝟙_M : M) 𝟙_M).inv ≫ (𝟙 a ⊗_hom (HasUnitors.rightUnitor (𝟙_M : M)).hom)) hHex
    simpa only [IsAssociative.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      IsLeftUnital.id_comp, IsRightUnital.comp_id] using h1
  have hLHS :
      (hB.braiding (𝟙_M ⊗ 𝟙_M) a).hom ≫ (𝟙 a ⊗_hom (HasUnitors.rightUnitor (𝟙_M : M)).hom) =
      (HasAssociator.associator 𝟙_M 𝟙_M a).inv ≫
      ((𝟙 𝟙_M ⊗_hom (HasUnitors.leftUnitor a).hom) ≫ (hB.braiding 𝟙_M a).hom) := by
    rw [← hB.braiding_naturality (HasUnitors.rightUnitor (𝟙_M : M)).hom (𝟙 a)]
    have hTri : ((HasUnitors.rightUnitor (𝟙_M : M)).hom ⊗_hom 𝟙 a) =
        (HasAssociator.associator 𝟙_M 𝟙_M a).inv ≫ (𝟙 𝟙_M ⊗_hom (HasUnitors.leftUnitor a).hom) :=
      Iso.inv_comp_eq (HasAssociator.associator 𝟙_M 𝟙_M a) (HasTriangle.triangle 𝟙_M a)
    rw [hTri, IsAssociative.assoc]
  have hRHS :
      (HasAssociator.associator 𝟙_M 𝟙_M a).inv ≫
      (𝟙 𝟙_M ⊗_hom (hB.braiding 𝟙_M a).hom) ≫
      (HasAssociator.associator 𝟙_M a 𝟙_M).hom ≫
      ((hB.braiding 𝟙_M a).hom ⊗_hom 𝟙 𝟙_M) ≫
      (HasAssociator.associator a 𝟙_M 𝟙_M).inv ≫
      (𝟙 a ⊗_hom (HasUnitors.rightUnitor 𝟙_M).hom) =
      (HasAssociator.associator 𝟙_M 𝟙_M a).inv ≫
      ((𝟙 𝟙_M ⊗_hom ((hB.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom)) ≫
       (hB.braiding 𝟙_M a).hom) := by
    have hK : (HasAssociator.associator a (𝟙_M : M) 𝟙_M).inv ≫
        (𝟙 a ⊗_hom (HasUnitors.rightUnitor 𝟙_M).hom) = (HasUnitors.rightUnitor (a ⊗ 𝟙_M)).hom :=
      (Iso.inv_comp_eq (HasAssociator.associator a 𝟙_M 𝟙_M) (kelly_right_unitor_tensor a 𝟙_M)).symm
    rw [hK, HasUnitors.right_naturality (hB.braiding 𝟙_M a).hom]
    rw [← IsAssociative.assoc (HasAssociator.associator 𝟙_M a 𝟙_M).hom,
        kelly_right_unitor_tensor 𝟙_M a]
    tensor_norm
  rw [hLHS, hRHS] at hScaled
  have hStep := Iso.cancel_inv_left (HasAssociator.associator (𝟙_M : M) 𝟙_M a) hScaled
  exact Iso.cancel_right (hB.braiding 𝟙_M a) hStep

end Monoidal.Coherence
