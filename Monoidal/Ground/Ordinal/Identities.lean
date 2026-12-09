import Monoidal.Ground.Ordinal.Operators

/-!
# Monoidal.Ground.Ordinal.Identities (Coface-Coface & Codegeneracy-Codegeneracy Laws)

Zero category imports. Mac Lane *CWM* VII.5 (Eq. 11 & 12, p. 177):
1. `δ_i ≫ δ_j = δ_{j-1} ≫ δ_i` for `i < j`.
2. `σ_j ≫ σ_i = σ_i ≫ σ_{j-1}` for `i < j`.
-/

namespace Monoidal.Ground.Ordinal

/-- Mac Lane VII.5.11: `δ_i ≫ δ_j = δ_{j-1} ≫ δ_i` for `i < j`. -/
theorem delta_comp_delta (n : Nat) (i : Fin (n + 1)) (j : Fin (n + 2)) (hij : i.val < j.val) :
    (delta n i).comp (delta (n + 1) j) =
    (delta n ⟨j.val - 1, by omega⟩).comp (delta (n + 1) ⟨i.val, by omega⟩) := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, delta]
  split <;> dsimp only <;> split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try dsimp only at *) <;> omega

/-- Mac Lane VII.5.12: `σ_j ≫ σ_i = σ_i ≫ σ_{j-1}` for `i < j` (on `n + 2 → n`). -/
theorem sigma_comp_sigma (n : Nat) (i : Fin n) (j : Fin (n + 1)) (hij : i.val < j.val) :
    (sigma (n + 1) j).comp (sigma n i) =
    (sigma (n + 1) ⟨i.val, by omega⟩).comp (sigma n ⟨j.val - 1, by omega⟩) := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, sigma]
  split <;> dsimp only <;> split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try dsimp only at *) <;> omega

end Monoidal.Ground.Ordinal
