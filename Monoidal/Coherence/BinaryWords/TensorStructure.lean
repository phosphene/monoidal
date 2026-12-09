import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.BinaryWords.Syntax
import Monoidal.Coherence.BinaryWords.Category

universe v u

/-!
# Monoidal.Coherence.BinaryWords.TensorStructure (Tensor Structure on Binary Words)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §2).
Tensor product bifunctor on the category of binary words.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Tensor product bifunctor on the category of binary words. -/
def wordTensor : (Word × Word) ⥤ Word where
  obj p := Word.tensor p.1 p.2
  map {p q} f := by
    cases f with | mk fst snd =>
    cases fst with | can h1 =>
    cases snd with | can h2 =>
    exact WordHom.can (by
      show length (Word.tensor p.1 p.2) = length (Word.tensor q.1 q.2)
      dsimp [length]
      rw [h1, h2])
  map_id _ := WordHom.subsingleton _ _ _ _
  map_comp _ _ := WordHom.subsingleton _ _ _ _

instance : HasTensor Word where
  tensor := wordTensor
  unit := Word.unit

end Monoidal.Coherence.BinaryWords
