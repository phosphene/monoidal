import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Braiding.Core
import Monoidal.Tactics.Category

universe v u

/-!
# Monoidal.Coherence.Braiding.YangBaxter (Categorical Yang–Baxter Braid Equation)

Joyal & Street (1993) Proposition 2.1: Every braided monoidal category satisfies
the Yang–Baxter (braid group `B_3`) equation for triple tensor products.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category

/-- Categorical Yang–Baxter equation in any (non-strict) braided monoidal category. -/
theorem yang_baxter {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hB : BraidedMonoidalCategory.{v, u} M] (a b c : M) :
    ((hB.braiding a b).hom ⊗_hom 𝟙 c) ≫
    (HasAssociator.associator b a c).inv ≫
    (𝟙 b ⊗_hom (hB.braiding a c).hom) ≫
    (HasAssociator.associator b c a).hom ≫
    ((hB.braiding b c).hom ⊗_hom 𝟙 a) =
    (HasAssociator.associator a b c).inv ≫
    (𝟙 a ⊗_hom (hB.braiding b c).hom) ≫
    (HasAssociator.associator a c b).hom ≫
    ((hB.braiding a c).hom ⊗_hom 𝟙 b) ≫
    (HasAssociator.associator c a b).inv ≫
    (𝟙 c ⊗_hom (hB.braiding a b).hom) ≫
    (HasAssociator.associator c b a).hom := by
  have h1 := hB.hexagon_one a b c
  have h2 := hB.hexagon_one a c b
  have hL :
      ((hB.braiding a b).hom ⊗_hom 𝟙 c) ≫
      (HasAssociator.associator b a c).inv ≫
      (𝟙 b ⊗_hom (hB.braiding a c).hom) ≫
      (HasAssociator.associator b c a).hom =
      (HasAssociator.associator a b c).inv ≫ (hB.braiding a (b ⊗ c)).hom := by
    have := congrArg (fun k => k ≫ (HasAssociator.associator b c a).hom) h1
    simpa only [IsAssociative.assoc, Iso.inv_hom_id, IsRightUnital.comp_id] using this.symm
  have hR :
      (HasAssociator.associator a c b).hom ≫
      ((hB.braiding a c).hom ⊗_hom 𝟙 b) ≫
      (HasAssociator.associator c a b).inv ≫
      (𝟙 c ⊗_hom (hB.braiding a b).hom) ≫
      (HasAssociator.associator c b a).hom =
      (hB.braiding a (c ⊗ b)).hom := by
    have := congrArg (fun k => (HasAssociator.associator a c b).hom ≫ k ≫ (HasAssociator.associator c b a).hom) h2
    simpa only [IsAssociative.assoc, Iso.hom_inv_id, Iso.inv_hom_id,
      Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      IsLeftUnital.id_comp, IsRightUnital.comp_id] using this.symm
  calc ((hB.braiding a b).hom ⊗_hom 𝟙 c) ≫
        (HasAssociator.associator b a c).inv ≫
        (𝟙 b ⊗_hom (hB.braiding a c).hom) ≫
        (HasAssociator.associator b c a).hom ≫
        ((hB.braiding b c).hom ⊗_hom 𝟙 a)
      = (((hB.braiding a b).hom ⊗_hom 𝟙 c) ≫
         (HasAssociator.associator b a c).inv ≫
         (𝟙 b ⊗_hom (hB.braiding a c).hom) ≫
         (HasAssociator.associator b c a).hom) ≫
        ((hB.braiding b c).hom ⊗_hom 𝟙 a) := by cat_assoc
    _ = ((HasAssociator.associator a b c).inv ≫ (hB.braiding a (b ⊗ c)).hom) ≫
        ((hB.braiding b c).hom ⊗_hom 𝟙 a) := by rw [hL]
    _ = (HasAssociator.associator a b c).inv ≫
        ((hB.braiding a (b ⊗ c)).hom ≫ ((hB.braiding b c).hom ⊗_hom 𝟙 a)) := IsAssociative.assoc _ _ _
    _ = (HasAssociator.associator a b c).inv ≫
        ((𝟙 a ⊗_hom (hB.braiding b c).hom) ≫ (hB.braiding a (c ⊗ b)).hom) := by
          rw [← hB.braiding_naturality (𝟙 a) (hB.braiding b c).hom]
    _ = (HasAssociator.associator a b c).inv ≫
        (𝟙 a ⊗_hom (hB.braiding b c).hom) ≫
        (HasAssociator.associator a c b).hom ≫
        ((hB.braiding a c).hom ⊗_hom 𝟙 b) ≫
        (HasAssociator.associator c a b).inv ≫
        (𝟙 c ⊗_hom (hB.braiding a b).hom) ≫
        (HasAssociator.associator c b a).hom := by rw [← hR]

end Monoidal.Coherence
