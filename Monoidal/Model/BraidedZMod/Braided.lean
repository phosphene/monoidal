import Monoidal.Coherence
import Monoidal.Model.BraidedZMod.Core

/-!
# Monoidal.Model.BraidedZMod.Braided (Non-Symmetric Braided Monoidal Structure)

Equips `BraidedObj` with `MonoidalCategory` and non-symmetric `BraidedMonoidalCategory`
via braiding phase `γ_{a,b} = 2^{a·b} mod 5`, proving `braiding_not_symmetric`.
-/

namespace Monoidal.Model.BraidedZMod

open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

instance : HasAssociator.{0, 0} BraidedObj where
  associator a b c := mkBraidedIso (congrArg BraidedObj.mk (Nat.add_assoc a.deg b.deg c.deg).symm)
    1 1 (ZMod5.one_mul 1) (ZMod5.one_mul 1)
  naturality f g h := BraidedHom.ext (by
    change (f.coeff * (g.coeff * h.coeff)) * 1 = 1 * ((f.coeff * g.coeff) * h.coeff)
    rw [ZMod5.mul_one, ZMod5.one_mul, ZMod5.mul_assoc])

instance : HasUnitors.{0, 0} BraidedObj where
  leftUnitor a := mkBraidedIso (congrArg BraidedObj.mk (Nat.zero_add a.deg)) 1 1 (ZMod5.one_mul 1) (ZMod5.one_mul 1)
  rightUnitor a := mkBraidedIso (congrArg BraidedObj.mk (Nat.add_zero a.deg)) 1 1 (ZMod5.one_mul 1) (ZMod5.one_mul 1)
  left_naturality f := BraidedHom.ext (by
    change (1 * f.coeff) * 1 = 1 * f.coeff; rw [ZMod5.one_mul, ZMod5.mul_one])
  right_naturality f := BraidedHom.ext (by
    change (f.coeff * 1) * 1 = 1 * f.coeff; rw [ZMod5.mul_one, ZMod5.mul_one, ZMod5.one_mul])

instance : HasPentagon.{0, 0} BraidedObj where pentagon _ _ _ _ := BraidedHom.ext rfl
instance : HasTriangle.{0, 0} BraidedObj where triangle _ _ := BraidedHom.ext rfl
instance : MonoidalCategory.{0, 0} BraidedObj where

private theorem pow2_four_mul (k : Nat) : ZMod5.pow2 (4 * k) = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hStep : 4 * (m + 1) = 4 + 4 * m := by omega
    rw [hStep, ZMod5.pow2_add, ih, ZMod5.mul_one]; rfl

private theorem pow2_inv_mul (k : Nat) : ZMod5.pow2 k * ZMod5.pow2 (3 * k) = 1 := by
  rw [← ZMod5.pow2_add]
  have h4 : k + 3 * k = 4 * k := by omega
  rw [h4]; exact pow2_four_mul k

instance : BraidedMonoidalCategory.{0, 0} BraidedObj where
  braiding a b := mkBraidedIso (congrArg BraidedObj.mk (Nat.add_comm a.deg b.deg))
    (ZMod5.pow2 (a.deg * b.deg)) (ZMod5.pow2 (3 * (a.deg * b.deg)))
    (pow2_inv_mul _) (by rw [ZMod5.mul_comm]; exact pow2_inv_mul _)
  braiding_naturality f g := BraidedHom.ext (by
    change (f.coeff * g.coeff) * ZMod5.pow2 _ = ZMod5.pow2 _ * (g.coeff * f.coeff)
    cases f.eq; cases g.eq; rw [ZMod5.mul_comm f.coeff g.coeff, ZMod5.mul_comm])
  hexagon_one a b c := BraidedHom.ext (by
    change 1 * (ZMod5.pow2 (a.deg * (b.deg + c.deg)) * 1) =
      (ZMod5.pow2 (a.deg * b.deg) * 1) * (1 * (1 * ZMod5.pow2 (a.deg * c.deg)))
    simp only [ZMod5.one_mul, ZMod5.mul_one, Nat.mul_add, ZMod5.pow2_add])
  hexagon_two a b c := BraidedHom.ext (by
    change 1 * (ZMod5.pow2 ((a.deg + b.deg) * c.deg) * 1) =
      (1 * ZMod5.pow2 (b.deg * c.deg)) * (1 * (ZMod5.pow2 (a.deg * c.deg) * 1))
    simp only [ZMod5.one_mul, Nat.add_mul, ZMod5.pow2_add, ZMod5.mul_comm])

/-- Witness that `BraidedObj` is strictly braided and NOT symmetric (`4 ≠ 1 mod 5`). -/
theorem braiding_not_symmetric :
    (BraidedMonoidalCategory.braiding (⟨1⟩ : BraidedObj) ⟨1⟩).hom ≫
    (BraidedMonoidalCategory.braiding (⟨1⟩ : BraidedObj) ⟨1⟩).hom ≠
    𝟙 ((⟨1⟩ : BraidedObj) ⊗ ⟨1⟩) := by
  intro h; have hc := congrArg BraidedHom.coeff h; revert hc; decide

end Monoidal.Model.BraidedZMod
