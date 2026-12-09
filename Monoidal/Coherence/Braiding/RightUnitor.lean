import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Kelly
import Monoidal.Coherence.Braiding.Core
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.Braiding.RightUnitor (`ρ_a = γ_{a, I} ≫ λ_a`)

Derives Joyal–Street's right-unitor braiding identity in ANY `BraidedMonoidalCategory`
directly from `hexagon_one`, Triangle, and Kelly's theorems.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- In any braided monoidal category, `ρ_a = γ_{a, I} ≫ λ_a` (derived from `hexagon_one` + Kelly). -/
theorem braiding_right_unitor {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hB : BraidedMonoidalCategory.{v, u} M] (a : M) :
    (HasUnitors.rightUnitor a).hom =
    (hB.braiding a 𝟙_M).hom ≫ (HasUnitors.leftUnitor a).hom := by
  apply cancel_tensor_right_unit
  have hHex := hB.hexagon_one a (𝟙_M : M) (𝟙_M : M)
  have hScaled :
      (hB.braiding a (𝟙_M ⊗ 𝟙_M)).hom ≫ ((HasUnitors.leftUnitor (𝟙_M : M)).hom ⊗_hom 𝟙 a) =
      (HasAssociator.associator a 𝟙_M 𝟙_M).hom ≫
      ((hB.braiding a 𝟙_M).hom ⊗_hom 𝟙 𝟙_M) ≫
      (HasAssociator.associator 𝟙_M a 𝟙_M).inv ≫
      (𝟙 𝟙_M ⊗_hom (hB.braiding a 𝟙_M).hom) ≫
      (HasAssociator.associator 𝟙_M 𝟙_M a).hom ≫
      ((HasUnitors.leftUnitor 𝟙_M).hom ⊗_hom 𝟙 a) := by
    have h1 := congrArg (fun k => (HasAssociator.associator a (𝟙_M : M) 𝟙_M).hom ≫ k ≫
      (HasAssociator.associator (𝟙_M : M) 𝟙_M a).hom ≫ ((HasUnitors.leftUnitor (𝟙_M : M)).hom ⊗_hom 𝟙 a)) hHex
    simpa only [IsAssociative.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      IsLeftUnital.id_comp, IsRightUnital.comp_id] using h1
  have hLHS :
      (hB.braiding a (𝟙_M ⊗ 𝟙_M)).hom ≫ ((HasUnitors.leftUnitor (𝟙_M : M)).hom ⊗_hom 𝟙 a) =
      (HasAssociator.associator a 𝟙_M 𝟙_M).hom ≫
      (((HasUnitors.rightUnitor a).hom ⊗_hom 𝟙 𝟙_M) ≫ (hB.braiding a 𝟙_M).hom) := by
    rw [← hB.braiding_naturality (𝟙 a) (HasUnitors.leftUnitor (𝟙_M : M)).hom,
        ← HasTriangle.triangle a 𝟙_M, IsAssociative.assoc]
  have hInvLam :
      (HasAssociator.associator (𝟙_M : M) a 𝟙_M).inv ≫ (HasUnitors.leftUnitor (a ⊗ 𝟙_M)).hom =
      ((HasUnitors.leftUnitor a).hom ⊗_hom 𝟙 𝟙_M) := by
    rw [← kelly_left_unitor_tensor a 𝟙_M, ← IsAssociative.assoc,
        (HasAssociator.associator (𝟙_M : M) a 𝟙_M).inv_hom_id, IsLeftUnital.id_comp]
  have hRHS :
      (HasAssociator.associator a 𝟙_M 𝟙_M).hom ≫
      ((hB.braiding a 𝟙_M).hom ⊗_hom 𝟙 𝟙_M) ≫
      (HasAssociator.associator 𝟙_M a 𝟙_M).inv ≫
      (𝟙 𝟙_M ⊗_hom (hB.braiding a 𝟙_M).hom) ≫
      (HasAssociator.associator 𝟙_M 𝟙_M a).hom ≫
      ((HasUnitors.leftUnitor 𝟙_M).hom ⊗_hom 𝟙 a) =
      (HasAssociator.associator a 𝟙_M 𝟙_M).hom ≫
      ((((hB.braiding a 𝟙_M).hom ≫ (HasUnitors.leftUnitor a).hom) ⊗_hom 𝟙 𝟙_M) ≫
       (hB.braiding a 𝟙_M).hom) := by
    rw [kelly_left_unitor_tensor 𝟙_M a, HasUnitors.left_naturality (hB.braiding a 𝟙_M).hom]
    rw [← IsAssociative.assoc (HasAssociator.associator 𝟙_M a 𝟙_M).inv, hInvLam]
    tensor_norm
  rw [hLHS, hRHS] at hScaled
  have hStep := Iso.cancel_left (HasAssociator.associator a (𝟙_M : M) 𝟙_M) hScaled
  exact Iso.cancel_right (hB.braiding a 𝟙_M) hStep

end Monoidal.Coherence
