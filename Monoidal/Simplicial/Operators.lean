import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Simplicial.Basic

/-!
# Monoidal.Simplicial.Operators (Coface and Codegeneracy Maps in Δ)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §5, pp. 176–177):
- **Coface maps** $\delta_i^n : n \to n+1$ for $i \in \{0, \dots, n\}$ (Eq. 4).
  $\delta_i$ is the unique monotone injection omitting $i$.
- **Codegeneracy maps** $\sigma_j^n : n+1 \to n$ for $j \in \{0, \dots, n-1\}$ (Eq. 6).
  $\sigma_j$ is the unique monotone surjection doubling $j$ ($\sigma_j(j) = \sigma_j(j+1)$).
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive

/-- The coface map $\delta_i : n \to n + 1$ (omitting $i$). -/
def delta (n : Nat) (i : Fin (n + 1)) : SimplicialHom n (n + 1) where
  toFun k :=
    if h : k.val < i.val then
      ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩
    else
      ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  monotone k1 k2 hle := by
    dsimp
    split
    · rename_i h1
      split
      · rename_i h2
        dsimp; exact hle
      · rename_i h2
        dsimp; omega
    · rename_i h1
      split
      · rename_i h2
        omega
      · rename_i h2
        dsimp; omega

/-- The codegeneracy map $\sigma_j : n + 1 \to n$ (doubling $j$). -/
def sigma (n : Nat) (j : Fin n) : SimplicialHom (n + 1) n where
  toFun k :=
    if h : k.val ≤ j.val then
      ⟨k.val, Nat.lt_of_le_of_lt h j.isLt⟩
    else
      have hgt : k.val > j.val := Nat.gt_of_not_le h
      have hpos : k.val > 0 := Nat.lt_of_le_of_lt (Nat.zero_le j.val) hgt
      ⟨k.val - 1, by
        have := k.isLt
        omega⟩
  monotone k1 k2 hle := by
    dsimp
    split
    · rename_i h1
      split
      · rename_i h2
        dsimp; exact hle
      · rename_i h2
        dsimp; omega
    · rename_i h1
      split
      · rename_i h2
        omega
      · rename_i h2
        dsimp; omega

end Monoidal.Simplicial
