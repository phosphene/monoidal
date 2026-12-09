import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators

/-!
# Monoidal.Simplicial.Commutation (Codegeneracy-Coface Commutations in Δ)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §5, p. 177, VII.5.13).
Codegeneracy-coface commutation identities:
$\delta_i \gg \sigma_i = \text{id}$ and $\delta_{i+1} \gg \sigma_i = \text{id}$.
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

end Monoidal.Simplicial
