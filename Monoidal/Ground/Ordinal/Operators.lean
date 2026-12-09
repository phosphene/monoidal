import Monoidal.Ground.Ordinal.OrdMap

/-!
# Monoidal.Ground.Ordinal.Operators (Tier I Coface δ and Codegeneracy σ Maps)

Zero category imports. Mac Lane *CWM* VII.5 (pp. 176–177):
- `delta n i : OrdMap n (n + 1)` (unique monotone injection omitting `i`).
- `sigma n j : OrdMap (n + 1) n` (unique monotone surjection doubling `j`).
-/

namespace Monoidal.Ground.Ordinal

/-- Coface map `δ_i : n → n + 1` omitting `i`. -/
def delta (n : Nat) (i : Fin (n + 1)) : OrdMap n (n + 1) where
  toFun k :=
    if h : k.val < i.val then
      ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
    else
      ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  monotone k1 k2 hle := by
    split <;> split <;> dsimp <;> omega

/-- Codegeneracy map `σ_j : n + 1 → n` doubling `j`. -/
def sigma (n : Nat) (j : Fin n) : OrdMap (n + 1) n where
  toFun k :=
    if h : k.val ≤ j.val then
      ⟨k.val, Nat.lt_of_le_of_lt h j.isLt⟩
    else
      ⟨k.val - 1, by have := k.isLt; omega⟩
  monotone k1 k2 hle := by
    split <;> split <;> dsimp <;> omega

end Monoidal.Ground.Ordinal
