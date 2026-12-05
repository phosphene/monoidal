import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Basic
import Monoidal.Coherence.BinaryWords.Syntax

universe v u

/-!
# Monoidal.Coherence.BinaryWords.FreeCategory (The Free Monoidal Category on One Generator)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §2, Theorem 1, pp. 165–166):
Mac Lane constructs the category $\mathcal{W}$ of binary words:
- "For any two binary words $v$ and $w$ of the same length, introduce one arrow $v \to w$."
- "These words with these arrows form a category $\mathcal{W}$ (a preorder with every arrow invertible)."
- "It is a monoidal category under multiplication $v, w \mapsto v \otimes w$, with unit $e_0$,
  and with $\alpha, \lambda, \rho$ the appropriate (and necessarily unique) arrows."
- "By its very construction (unique arrows $v \to w$) every diagram in $\mathcal{W}$ will commute."
- "Theorem 1: For any monoidal category $\mathcal{B}$ and any object $b \in \mathcal{B}$,
  there is a unique morphism $\mathcal{W} \to \mathcal{B}$ of monoidal categories with $(-) \mapsto b$."
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Hom-type between binary words: a unique arrow exists if and only if lengths are equal. -/
inductive WordHom : Word → Word → Type 0 where
  | can {v w : Word} (h : length v = length w) : WordHom v w

theorem WordHom.subsingleton (v w : Word) (f g : WordHom v w) : f = g := by
  cases f; cases g; rfl

instance : Quiver Word where
  Hom := WordHom

instance : HasId Word where
  id _ := WordHom.can rfl

instance : HasComp Word where
  comp {u v w} f g := by
    cases f with | can h1 =>
    cases g with | can h2 =>
    exact WordHom.can (Eq.trans h1 h2)

instance : IsAssociative Word where
  assoc _ _ _ := WordHom.subsingleton _ _ _ _

instance : IsLeftUnital Word where
  id_comp _ := WordHom.subsingleton _ _ _ _

instance : IsRightUnital Word where
  comp_id _ := WordHom.subsingleton _ _ _ _

instance : IsUnital Word where

instance : Category Word where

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

instance : HasAssociator Word where
  associator a b c := {
    hom := WordHom.can (by
      show length (a ⊗ (b ⊗ c)) = length ((a ⊗ b) ⊗ c)
      change length (Word.tensor a (Word.tensor b c)) = length (Word.tensor (Word.tensor a b) c)
      dsimp [length]
      omega)
    inv := WordHom.can (by
      show length ((a ⊗ b) ⊗ c) = length (a ⊗ (b ⊗ c))
      change length (Word.tensor (Word.tensor a b) c) = length (Word.tensor a (Word.tensor b c))
      dsimp [length]
      omega)
    hom_inv_id := WordHom.subsingleton _ _ _ _
    inv_hom_id := WordHom.subsingleton _ _ _ _
  }
  naturality _ _ _ := WordHom.subsingleton _ _ _ _

instance : HasUnitors Word where
  leftUnitor a := {
    hom := WordHom.can (by
      show length (𝟙_M ⊗ a) = length a
      change length (Word.tensor Word.unit a) = length a
      dsimp [length]
      exact Nat.zero_add (length a))
    inv := WordHom.can (by
      show length a = length (𝟙_M ⊗ a)
      change length a = length (Word.tensor Word.unit a)
      dsimp [length]
      exact (Nat.zero_add (length a)).symm)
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
