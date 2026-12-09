import Monoidal.Primitive
import Monoidal.Coherence.BinaryWords.Syntax

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Category (Category of Binary Words)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §2, Theorem 1, pp. 165–166).
Thin category $\mathcal{W}$ where an arrow exists between words of equal length.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Primitive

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

end Monoidal.Coherence.BinaryWords
