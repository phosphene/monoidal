import Monoidal.Primitive
import Monoidal.Simplicial.Basic

universe v u

/-!
# Monoidal.Simplicial.Addition (Ordinal Addition of Simplicial Morphisms)

## Conceptual Genealogy
Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §5, p. 175).
Ordinal addition of monotone functions: $f + g$ placed side by side.
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive

/-- Ordinal addition of monotone functions: f + g placed side by side (Mac Lane CWM VII.5, p. 175). -/
def addHom {m1 n1 m2 n2 : Nat} (f : SimplicialHom m1 n1) (g : SimplicialHom m2 n2) :
    SimplicialHom (m1 + m2) (n1 + n2) where
  toFun k :=
    if h : k.val < m1 then
      ⟨(f.toFun ⟨k.val, h⟩).val, by
        have := (f.toFun ⟨k.val, h⟩).isLt
        omega⟩
    else
      have hge : k.val ≥ m1 := Nat.ge_of_not_lt h
      ⟨n1 + (g.toFun ⟨k.val - m1, by
        have := k.isLt
        omega⟩).val, by
        have := (g.toFun ⟨k.val - m1, by omega⟩).isLt
        omega⟩
  monotone k1 k2 hle := by
    dsimp
    split
    · rename_i h1
      split
      · rename_i h2
        have h_sub : (⟨k1.val, h1⟩ : Fin m1).val ≤ (⟨k2.val, h2⟩ : Fin m1).val := hle
        have := f.monotone ⟨k1.val, h1⟩ ⟨k2.val, h2⟩ h_sub
        dsimp at this ⊢
        exact this
      · rename_i h2
        have := (f.toFun ⟨k1.val, h1⟩).isLt
        dsimp
        omega
    · rename_i h1
      split
      · rename_i h2
        omega
      · rename_i h2
        have h_sub : (⟨k1.val - m1, by omega⟩ : Fin m2).val ≤ (⟨k2.val - m1, by omega⟩ : Fin m2).val := Nat.sub_le_sub_right hle m1
        have := g.monotone ⟨k1.val - m1, by omega⟩ ⟨k2.val - m1, by omega⟩ h_sub
        dsimp at this ⊢
        omega

end Monoidal.Simplicial
