import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators

/-!
# Monoidal.Simplicial.Identities (The Cosimplicial Identities in Δ)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §5, pp. 177–178).
Coface-coface commutation identity (Mac Lane CWM VII.5.11).
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive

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
