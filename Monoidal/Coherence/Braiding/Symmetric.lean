import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Braiding.Core
import Monoidal.Coherence.Braiding.Unitor
import Monoidal.Tactics.Category

universe v u

/-!
# Monoidal.Coherence.Braiding.Symmetric (Symmetric Monoidal Categories)

Mac Lane *CWM* VII.7 & XI.1. Tightened: `unit_braiding` is NO LONGER postulated as an
axiom because `braiding_right_unitor` and `braiding_left_unitor` are already proved in
`Braiding.Unitor` for every `BraidedMonoidalCategory`.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category

/-- A Symmetric Monoidal Category: a braided monoidal category whose braiding is involutive. -/
class SymmetricMonoidalCategory (M : Type u) [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] extends BraidedMonoidalCategory.{v, u} M where
  symmetry : ∀ (a b : M),
    (braiding a b).hom ≫ (braiding b a).hom = 𝟙 (a ⊗ b)

/-- In a symmetric monoidal category, `γ_{a,b}.inv = γ_{b,a}.hom`. -/
theorem braiding_inv_eq_hom_symm {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [hS : SymmetricMonoidalCategory.{v, u} M] (a b : M) :
    (hS.braiding a b).inv = (hS.braiding b a).hom := by
  have h : (hS.braiding a b).hom ≫ (hS.braiding a b).inv =
      (hS.braiding a b).hom ≫ (hS.braiding b a).hom := by
    rw [(hS.braiding a b).hom_inv_id, hS.symmetry a b]
  iso_cancel_left

/-- Backwards alias for Mac Lane VII.7.2 (now proved in all braided monoidal categories). -/
theorem left_unitor_from_right_braiding {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [BraidedMonoidalCategory.{v, u} M] (a : M) :
    (HasUnitors.leftUnitor a).hom =
    (BraidedMonoidalCategory.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom :=
  braiding_left_unitor a

end Monoidal.Coherence
