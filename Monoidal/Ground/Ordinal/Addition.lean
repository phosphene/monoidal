import Monoidal.Ground.Ordinal.OrdMap

/-!
# Monoidal.Ground.Ordinal.Addition (Tier I Ordinal Addition of Monotone Maps)

Zero category imports. Side-by-side ordinal sum `addMap f g : OrdMap (m1 + m2) (n1 + n2)`
with functoriality (`addMap_id`, `addMap_comp`) and associativity/unit coherence casts.
-/

namespace Monoidal.Ground.Ordinal

/-- Side-by-side ordinal sum `f + g : OrdMap (m1 + m2) (n1 + n2)`. -/
def addMap {m1 n1 m2 n2 : Nat} (f : OrdMap m1 n1) (g : OrdMap m2 n2) :
    OrdMap (m1 + m2) (n1 + n2) where
  toFun k :=
    if h : k.val < m1 then
      ⟨(f.toFun ⟨k.val, h⟩).val, by have := (f.toFun ⟨k.val, h⟩).isLt; omega⟩
    else
      ⟨n1 + (g.toFun ⟨k.val - m1, by have := k.isLt; omega⟩).val,
        by have := (g.toFun ⟨k.val - m1, by omega⟩).isLt; omega⟩
  monotone k1 k2 hle := by
    split
    · rename_i h1; split
      · rename_i h2; exact f.monotone ⟨k1.val, h1⟩ ⟨k2.val, h2⟩ hle
      · have := (f.toFun ⟨k1.val, h1⟩).isLt; dsimp; omega
    · rename_i h1; split
      · omega
      · have hg := g.monotone ⟨k1.val - m1, by omega⟩ ⟨k2.val - m1, by omega⟩
          (Nat.sub_le_sub_right hle m1)
        dsimp at hg ⊢; omega

theorem addMap_id (m n : Nat) : addMap (OrdMap.id m) (OrdMap.id n) = OrdMap.id (m + n) := by
  apply OrdMap.ext; intro k; apply Fin.ext; dsimp [addMap, OrdMap.id]; split <;> dsimp <;> omega

theorem addMap_comp {m1 n1 k1 m2 n2 k2 : Nat}
    (f1 : OrdMap m1 n1) (g1 : OrdMap n1 k1) (f2 : OrdMap m2 n2) (g2 : OrdMap n2 k2) :
    addMap (f1.comp g1) (f2.comp g2) = (addMap f1 f2).comp (addMap g1 g2) := by
  apply OrdMap.ext; intro k; apply Fin.ext
  simp only [addMap, OrdMap.comp]
  split
  · rename_i h1
    have hf : (f1.toFun ⟨k.val, h1⟩).val < n1 := (f1.toFun ⟨k.val, h1⟩).isLt
    simp only [hf, ↓reduceDIte]
  · rename_i h1
    have hnot : ¬(n1 + (f2.toFun ⟨k.val - m1, by have := k.isLt; omega⟩).val < n1) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; congr 2; ext; dsimp; omega

theorem addMap_cast_assoc {a a' b b' c c' : Nat}
    (f : OrdMap a a') (g : OrdMap b b') (h : OrdMap c c') :
    (addMap f (addMap g h)).comp (OrdMap.cast (Nat.add_assoc a' b' c').symm) =
    (OrdMap.cast (Nat.add_assoc a b c).symm).comp (addMap (addMap f g) h) := by
  apply OrdMap.ext; intro k; apply Fin.ext
  simp only [addMap, OrdMap.comp, OrdMap.cast]
  by_cases h1 : k.val < a
  · have h12 : k.val < a + b := by omega
    simp only [h1, h12, ↓reduceDIte]
  · by_cases h2 : k.val - a < b
    · have h12 : k.val < a + b := by omega
      simp only [h1, h2, h12, ↓reduceDIte]
    · have h12 : ¬(k.val < a + b) := by omega
      simp only [h1, h2, h12, ↓reduceDIte, Nat.add_assoc, Nat.sub_sub]

theorem addMap_cast_zero_left {a a' : Nat} (f : OrdMap a a') :
    (addMap (OrdMap.id 0) f).comp (OrdMap.cast (Nat.zero_add a')) =
    (OrdMap.cast (Nat.zero_add a)).comp f := by
  apply OrdMap.ext; intro k; apply Fin.ext
  simp only [addMap, OrdMap.comp, OrdMap.cast]
  have h0 : ¬(k.val < 0) := Nat.not_lt_zero _
  simp only [h0, ↓reduceDIte, Nat.zero_add, Nat.sub_zero]

theorem addMap_cast_zero_right {a a' : Nat} (f : OrdMap a a') :
    (addMap f (OrdMap.id 0)).comp (OrdMap.cast (Nat.add_zero a')) =
    (OrdMap.cast (Nat.add_zero a)).comp f := by
  apply OrdMap.ext; intro k; apply Fin.ext
  simp only [addMap, OrdMap.comp, OrdMap.cast]
  have ha : k.val < a := by have := k.isLt; omega
  simp only [ha, ↓reduceDIte]

end Monoidal.Ground.Ordinal
