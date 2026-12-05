import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Simplicial.Basic

universe v u

/-!
# Monoidal.Simplicial.Monoidal (Strict Monoidal Category Structure on Δ)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §5, p. 175):
"Ordinal addition is a bifunctor $+ : \Delta \times \Delta \to \Delta$, defined on
ordinals $n, m$ as the usual sum $n + m$ and on arrows $f : n \to n', g : m \to m'$ as:
$$(f + g)(i) = \begin{cases} f(i) & i = 0, \dots, n-1 \\ n' + g(i-n) & i = n, \dots, n+m-1 \end{cases}$$
(Thus the function $f + g$ is just $f$ and $g$ placed 'side by side'.)
Moreover, $\langle \Delta, +, 0 \rangle$ is a strict monoidal category."
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Ordinal addition of monotone functions: f + g placed side by side (Mac Lane CWM VII.5, p. 175). -/
def addHom {m1 n1 m2 n2 : Nat} (f : SimplicialHom m1 n1) (g : SimplicialHom m2 n2) :
    SimplicialHom (m1 + m2) (n1 + n2) where
  toFun k :=
    if h : k.val < m1 then
      ⟨(f.toFun ⟨k.val, h⟩).val, by
        have := (f.toFun ⟨k.val, h⟩).isLt
        omega⟩
    else
      have hge : k.val ≥ m1 := Nat.ge_of_not_lt h
      ⟨n1 + (g.toFun ⟨k.val - m1, by
        have := k.isLt
        omega⟩).val, by
        have := (g.toFun ⟨k.val - m1, by omega⟩).isLt
        omega⟩
  monotone k1 k2 hle := by
    dsimp
    split
    · rename_i h1
      split
      · rename_i h2
        have h_sub : (⟨k1.val, h1⟩ : Fin m1).val ≤ (⟨k2.val, h2⟩ : Fin m1).val := hle
        have := f.monotone ⟨k1.val, h1⟩ ⟨k2.val, h2⟩ h_sub
        dsimp at this ⊢
        exact this
      · rename_i h2
        have := (f.toFun ⟨k1.val, h1⟩).isLt
        dsimp
        omega
    · rename_i h1
      split
      · rename_i h2
        omega
      · rename_i h2
        have h_sub : (⟨k1.val - m1, by omega⟩ : Fin m2).val ≤ (⟨k2.val - m1, by omega⟩ : Fin m2).val := by
          dsimp; omega
        have := g.monotone ⟨k1.val - m1, by omega⟩ ⟨k2.val - m1, by omega⟩ h_sub
        dsimp at this ⊢
        omega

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
