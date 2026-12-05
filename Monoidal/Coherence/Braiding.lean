import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Basic

universe v u

/-!
# Monoidal.Coherence.Braiding (Braided and Symmetric Monoidal Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971 / 1997 Second Edition), *Categories for the Working Mathematician*,
Chapter XI ("Symmetry and Braidings in Monoidal Categories", pp. 251–266; see also VII.7).
Also André Joyal and Ross Street (1993), *Braided Tensor Categories*, Adv. Math. 102.

## Definition & Structure
A **Braided Monoidal Category** is a monoidal category `(M, ⊗, 𝟙_M, α, λ, ρ)` equipped with
a natural isomorphism:
`braiding a b : a ⊗ b ≅ b ⊗ a`
satisfying the two Joyal-Street **Hexagon Identities** (Mac Lane XI.1 (7)).
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- A Braided Monoidal Category (Joyal-Street 1993, Mac Lane XI.1). -/
class BraidedMonoidalCategory (M : Type u) [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] where
  braiding (a b : M) : Iso M (a ⊗ b) (b ⊗ a)
  braiding_naturality : ∀ {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b'),
    (f ⊗_hom g) ≫ (braiding a' b').hom = (braiding a b).hom ≫ (g ⊗_hom f)
  hexagon_one : ∀ (a b c : M),
    (HasAssociator.associator a b c).inv ≫
    (braiding a (b ⊗ c)).hom ≫
    (HasAssociator.associator b c a).inv =
    ((braiding a b).hom ⊗_hom 𝟙 c) ≫
    (HasAssociator.associator b a c).inv ≫
    (𝟙 b ⊗_hom (braiding a c).hom)
  hexagon_two : ∀ (a b c : M),
    (HasAssociator.associator a b c).hom ≫
    (braiding (a ⊗ b) c).hom ≫
    (HasAssociator.associator c a b).hom =
    (𝟙 a ⊗_hom (braiding b c).hom) ≫
    (HasAssociator.associator a c b).hom ≫
    ((braiding a c).hom ⊗_hom 𝟙 b)

/-- A Symmetric Monoidal Category (Mac Lane VII.7 and XI.1). -/
class SymmetricMonoidalCategory (M : Type u) [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] extends BraidedMonoidalCategory.{v, u} M where
  symmetry : ∀ (a b : M),
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b)
  unit_braiding : ∀ (a : M),
    (HasUnitors.rightUnitor a).hom = (braiding a 𝟙_M).hom ≫ (HasUnitors.leftUnitor a).hom

/-- In a symmetric monoidal category, `γ_{a,b}.inv = γ_{b,a}.hom`. -/
theorem braiding_inv_eq_hom_symm {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hS : SymmetricMonoidalCategory.{v, u} M] (a b : M) :
    (hS.braiding a b).inv = (hS.braiding b a).hom := by
  have hSymm := hS.symmetry a b
  have h : (hS.braiding a b).inv = (hS.braiding a b).inv ≫ 𝟙 (a ⊗ b) := by
    rw [IsRightUnital.comp_id]
  rw [h]
  rw [← hSymm]
  rw [← IsAssociative.assoc]
  rw [(hS.braiding a b).inv_hom_id]
  rw [IsLeftUnital.id_comp]

/-- The left unitor is expressed via right unitor and braiding (Mac Lane VII.7.2). -/
theorem left_unitor_from_right_braiding {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hS : SymmetricMonoidalCategory.{v, u} M] (a : M) :
    (HasUnitors.leftUnitor a).hom =
    (hS.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom := by
  have hUnit := hS.unit_braiding a
  have hSymm := hS.symmetry 𝟙_M a
  have hComp : (hS.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom =
      (hS.braiding 𝟙_M a).hom ≫ ((hS.braiding a 𝟙_M).hom ≫ (HasUnitors.leftUnitor a).hom) := by
    congr 1
  rw [hComp]
  rw [← IsAssociative.assoc]
  rw [hSymm]
  rw [IsLeftUnital.id_comp]

end Monoidal.Coherence
