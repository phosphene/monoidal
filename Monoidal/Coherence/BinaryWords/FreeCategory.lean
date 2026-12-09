import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Basic
import Monoidal.Coherence.BinaryWords.Syntax
import Monoidal.Coherence.BinaryWords.Category
import Monoidal.Coherence.BinaryWords.TensorStructure

universe v u

/-!
# Monoidal.Coherence.BinaryWords.FreeCategory (Free Monoidal Category Coherence)
Saunders Mac Lane (*CWM* 1971, Chapter VII, §2, Theorem 1, pp. 165–166).
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

instance : HasAssociator Word where
  associator a b c := {
    hom := WordHom.can (by
      show length (a ⊗ (b ⊗ c)) = length ((a ⊗ b) ⊗ c)
      change length (Word.tensor a (Word.tensor b c)) = length (Word.tensor (Word.tensor a b) c)
      dsimp [length]; omega)
    inv := WordHom.can (by
      show length ((a ⊗ b) ⊗ c) = length (a ⊗ (b ⊗ c))
      change length (Word.tensor (Word.tensor a b) c) = length (Word.tensor a (Word.tensor b c))
      dsimp [length]; omega)
    hom_inv_id := WordHom.subsingleton _ _ _ _
    inv_hom_id := WordHom.subsingleton _ _ _ _
  }
  naturality _ _ _ := WordHom.subsingleton _ _ _ _

instance : HasUnitors Word where
  leftUnitor a := {
    hom := WordHom.can (by
      show length (𝟙_M ⊗ a) = length a
      change length (Word.tensor Word.unit a) = length a
      dsimp [length]; exact Nat.zero_add (length a))
    inv := WordHom.can (by
      show length a = length (𝟙_M ⊗ a)
      change length a = length (Word.tensor Word.unit a)
      dsimp [length]; exact (Nat.zero_add (length a)).symm)
    hom_inv_id := WordHom.subsingleton _ _ _ _
    inv_hom_id := WordHom.subsingleton _ _ _ _
  }
  rightUnitor a := {
    hom := WordHom.can (by
      show length (a ⊗ 𝟙_M) = length a
      change length (Word.tensor a Word.unit) = length a
      dsimp [length])
    inv := WordHom.can (by
      show length a = length (a ⊗ 𝟙_M)
      change length a = length (Word.tensor a Word.unit)
      dsimp [length])
    hom_inv_id := WordHom.subsingleton _ _ _ _
    inv_hom_id := WordHom.subsingleton _ _ _ _
  }
  left_naturality _ := WordHom.subsingleton _ _ _ _
  right_naturality _ := WordHom.subsingleton _ _ _ _

instance : HasPentagon Word where
  pentagon _ _ _ _ := WordHom.subsingleton _ _ _ _

instance : HasTriangle Word where
  triangle _ _ := WordHom.subsingleton _ _ _ _

/-- The free category on one generator forms a full monoidal category. -/
instance : MonoidalCategory Word where

/-- Mac Lane's Coherence Principle for the free word category:
Every diagram of formal binary words of the same length commutes. -/
theorem coherence_diagram_commutes (v w : Word) (p1 p2 : v ⟶ w) : p1 = p2 :=
  WordHom.subsingleton v w p1 p2

end Monoidal.Coherence.BinaryWords
