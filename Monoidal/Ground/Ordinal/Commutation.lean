import Monoidal.Ground.Ordinal.Operators

/-!
# Monoidal.Ground.Ordinal.Commutation (All Coface-Codegeneracy Identities in Δ)

Zero category imports. Completes all 3 cases of Mac Lane *CWM* VII.5.13 (p. 177):
- `i < j`: `δ_i ≫ σ_j = σ_{j-1} ≫ δ_i`
- `i = j` or `i = j + 1`: `δ_i ≫ σ_j = id`
- `j + 1 < i`: `δ_i ≫ σ_j = σ_j ≫ δ_{i-1}`
-/

namespace Monoidal.Ground.Ordinal

/-- Case 1 (`i < j`): `δ_i ≫ σ_j = σ_{j-1} ≫ δ_i` (on `n + 1 → n + 1`). -/
theorem delta_sigma_lt (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i.val < j.val) :
    (delta (n + 1) i).comp (sigma (n + 1) j) =
    (sigma n ⟨j.val - 1, by omega⟩).comp (delta n ⟨i.val, by omega⟩) := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, delta, sigma]
  split <;> dsimp only <;> split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try dsimp only at *) <;> omega

/-- Case 2a (`i = j`): `δ_j ≫ σ_j = id`. -/
theorem delta_sigma_same (n : Nat) (j : Fin n) :
    (delta n ⟨j.val, by omega⟩).comp (sigma n j) = OrdMap.id n := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, OrdMap.id, delta, sigma]
  split <;> dsimp only <;> split <;> dsimp only at * <;> omega

/-- Case 2b (`i = j + 1`): `δ_{j+1} ≫ σ_j = id`. -/
theorem delta_sigma_succ (n : Nat) (j : Fin n) :
    (delta n ⟨j.val + 1, by omega⟩).comp (sigma n j) = OrdMap.id n := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, OrdMap.id, delta, sigma]
  split <;> dsimp only <;> split <;> dsimp only at * <;> omega

/-- Case 3 (`j + 1 < i`): `δ_i ≫ σ_j = σ_j ≫ δ_{i-1}` (on `n + 1 → n + 1`). -/
theorem delta_sigma_gt (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.val + 1 < i.val) :
    (delta (n + 1) i).comp (sigma (n + 1) j) =
    (sigma n ⟨j.val, by omega⟩).comp (delta n ⟨i.val - 1, by omega⟩) := by
  apply OrdMap.ext; intro k
  apply Fin.ext
  simp only [OrdMap.comp, delta, sigma]
  split <;> dsimp only <;> split <;> dsimp only <;> split <;> dsimp only <;> (try split) <;> (try dsimp only at *) <;> omega

end Monoidal.Ground.Ordinal
