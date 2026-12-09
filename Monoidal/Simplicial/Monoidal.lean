import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Addition

universe v u

/-!
# Monoidal.Simplicial.Monoidal (Strict Monoidal Category Structure on Δ)

## Conceptual Genealogy
Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §5, p. 175).
Addition bifunctor $+ : \Delta \times \Delta \to \Delta$ and `HasTensor Nat`.
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- The addition bifunctor + : Δ × Δ ⥤ Δ (Mac Lane CWM VII.5, p. 175). -/
def addBifunctor : (Nat × Nat) ⥤ Nat where
  obj p := p.fst + p.snd
  map p := addHom p.fst p.snd
  map_id p := by
    apply SimplicialHom.ext
    intro k
    dsimp [addHom, HasId.id, SimplicialHom.id]
    split
    · rename_i h1
      rfl
    · rename_i h1
      ext
      dsimp
      omega
  map_comp {X Y Z} p q := by
    apply SimplicialHom.ext
    intro k
    dsimp [addHom, HasComp.comp, SimplicialHom.comp]
    split
    · rename_i h1
      dsimp
      have h_f : (p.fst.toFun ⟨k.val, h1⟩).val < Y.fst := (p.fst.toFun ⟨k.val, h1⟩).isLt
      split
      · rfl
      · omega
    · rename_i h1
      dsimp
      have h_not : ¬(Y.fst + (p.snd.toFun ⟨k.val - X.fst, by omega⟩).val < Y.fst) := by omega
      split
      · omega
      · ext
        dsimp
        congr 1
        congr 2
        ext
        dsimp
        omega

instance : HasTensor Nat where
  tensor := addBifunctor
  unit := 0

end Monoidal.Simplicial
