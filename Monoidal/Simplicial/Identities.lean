import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators

/-!
# Monoidal.Simplicial.Identities (The Cosimplicial Identities in Δ)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §5, pp. 177–178):
The coface and codegeneracy arrows in $\Delta$ satisfy the fundamental cosimplicial identities:

1. **Coface-Coface Commutation (Mac Lane CWM VII.5.11, p. 177):**
   $$\delta_i^n \gg \delta_j^{n+1} = \delta_{j-1}^n \gg \delta_i^{n+1} \quad \text{for } i < j$$

2. **Codegeneracy-Coface Commutation (Mac Lane CWM VII.5.13, p. 177):**
   $$\delta_i \gg \sigma_i = \text{id}$$
   $$\delta_{i+1} \gg \sigma_i = \text{id}$$
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive

/-- Mac Lane (1971, VII.5.13, p. 177): Middle identity δ_i ≫ σ_i = id. -/
theorem delta_sigma_same (n : Nat) (i : Fin n) :
    (HasComp.comp (Obj := Nat) (X := n) (Y := n + 1) (Z := n)
      (delta n ⟨i.val, by omega⟩) (sigma n i)) = 𝟙 n := by
  apply SimplicialHom.ext
  intro k
  dsimp [HasComp.comp, SimplicialHom.comp, HasId.id, SimplicialHom.id, delta, sigma]
  split
  · rename_i h1
    dsimp
    split
    · rename_i h2
      rfl
    · rename_i h2
      omega
  · rename_i h1
    dsimp
    split
    · rename_i h2
      omega
    · rename_i h2
      ext
      dsimp

/-- Mac Lane (1971, VII.5.13, p. 177): Middle identity δ_{i+1} ≫ σ_i = id. -/
theorem delta_sigma_succ (n : Nat) (i : Fin n) :
    (HasComp.comp (Obj := Nat) (X := n) (Y := n + 1) (Z := n)
      (delta n ⟨i.val + 1, by omega⟩) (sigma n i)) = 𝟙 n := by
  apply SimplicialHom.ext
  intro k
  dsimp [HasComp.comp, SimplicialHom.comp, HasId.id, SimplicialHom.id, delta, sigma]
  split
  · rename_i h1
    dsimp
    split
    · rename_i h2
      rfl
    · rename_i h2
      omega
  · rename_i h1
    dsimp
    split
    · rename_i h2
      omega
    · rename_i h2
      ext
      dsimp

/-- Mac Lane (1971, VII.5.11, p. 177): Coface identity δ_i ≫ δ_j = δ_{j-1} ≫ δ_i when i < j. -/
theorem delta_comp_delta (n : Nat) (i : Fin (n + 1)) (j : Fin (n + 2)) (hij : i.val < j.val) :
    (HasComp.comp (Obj := Nat) (X := n) (Y := n + 1) (Z := n + 1 + 1) (delta n i) (delta (n + 1) j)) =
    (HasComp.comp (Obj := Nat) (X := n) (Y := n + 1) (Z := n + 1 + 1)
      (delta n ⟨j.val - 1, by omega⟩) (delta (n + 1) ⟨i.val, by omega⟩)) := by
  apply SimplicialHom.ext
  intro k
  dsimp [HasComp.comp, SimplicialHom.comp, delta]
  split
  · rename_i h1
    dsimp
    split
    · split
      · dsimp
      · omega
    · omega
  · rename_i h1
    dsimp
    split
    · split
      · dsimp
      · omega
    · split
      · omega
      · dsimp
        split
        · omega
        · rfl

end Monoidal.Simplicial
