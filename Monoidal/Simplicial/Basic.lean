import Monoidal.Primitive
import Monoidal.Morphism

universe v u

/-!
# Monoidal.Simplicial.Basic (The Simplicial Category Δ)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §5,
"The Simplicial Category", pp. 175–180):

### Definition (Mac Lane CWM VII.5, p. 175)
The **augmented simplicial category** $\Delta$ has:
- **Objects:** Finite ordinals $n = \{0, 1, \dots, n-1\}$ indexed by $n \in \mathbb{N}$.
  In this category, $0$ is initial and $1$ is terminal.
- **Arrows:** Weakly monotone functions $f : n \to n'$, i.e., functions
  $f : \text{Fin } n \to \text{Fin } n'$ such that $i \le j \implies f(i) \le f(j)$.
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive
open Monoidal.Morphism

/-- A weakly monotone function between finite ordinals Fin m → Fin n. -/
structure SimplicialHom (m n : Nat) where
  toFun : Fin m → Fin n
  monotone : ∀ (i j : Fin m), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Extensionality: two simplicial morphisms are equal if their underlying functions agree. -/
theorem SimplicialHom.ext {m n : Nat} : ∀ {f g : SimplicialHom m n},
    (∀ i : Fin m, f.toFun i = g.toFun i) → f = g
  | ⟨f, hf⟩, ⟨g, hg⟩, h => by
    have : f = g := funext h
    subst this
    rfl

/-- Identity monotone map on Fin n. -/
def SimplicialHom.id (n : Nat) : SimplicialHom n n where
  toFun i := i
  monotone _ _ h := h

/-- Composition of monotone maps between finite ordinals. -/
def SimplicialHom.comp {m n k : Nat} (f : SimplicialHom m n) (g : SimplicialHom n k) :
    SimplicialHom m k where
  toFun i := g.toFun (f.toFun i)
  monotone i j h := g.monotone (f.toFun i) (f.toFun j) (f.monotone i j h)

/-- The category Δ of finite ordinals and order-preserving maps. -/
instance : Quiver Nat where
  Hom := SimplicialHom

instance : HasId Nat where
  id := SimplicialHom.id

instance : HasComp Nat where
  comp := SimplicialHom.comp

instance : IsAssociative Nat where
  assoc _ _ _ := SimplicialHom.ext (fun _ => rfl)

instance : IsLeftUnital Nat where
  id_comp _ := SimplicialHom.ext (fun _ => rfl)

instance : IsRightUnital Nat where
  comp_id _ := SimplicialHom.ext (fun _ => rfl)

instance : IsUnital Nat where

instance : Category Nat where

end Monoidal.Simplicial
