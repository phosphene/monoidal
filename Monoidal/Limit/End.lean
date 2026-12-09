import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.End (Ends: Universal Ending Wedges)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter IX.5 ("Ends", pp. 222–226).

## Definition & Theorem
An **End** of a functor `S : Cᵒᵖ × C ⥤ X` is an ending wedge `w : EndingWedge S e`
that is universal among all ending wedges into `S`. That is, for any ending wedge
`w' : EndingWedge S e'`, there exists a unique arrow `h : e' ⟶ e` such that
`h ≫ w.app c = w'.app c` for all `c : C`.

We write:
`e = ∫_c S(c, c)`
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Universal property of an End (Mac Lane IX.5, p. 222). -/
structure IsEnd
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X} {e : X}
    (w : EndingWedge S e) where
  lift {e' : X} (w' : EndingWedge S e') : e' ⟶ e
  lift_comm {e' : X} (w' : EndingWedge S e') (c : C) :
    lift w' ≫ w.app c = w'.app c
  uniq {e' : X} (w' : EndingWedge S e') (h : e' ⟶ e) :
    (∀ c : C, h ≫ w.app c = w'.app c) → h = lift w'

/-- The End of a bifunctor `S`, packaging the object, the universal wedge, and its universality. -/
structure EndOf
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    (S : (Cᵒᵖ × C) ⥤ X) where
  pt : X
  wedge : EndingWedge S pt
  isEnd : IsEnd wedge

/-- Uniqueness of Ends up to unique isomorphism (Mac Lane IX.5, p. 223). -/
def endIso
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X}
    (E₁ E₂ : EndOf S) : Iso X E₁.pt E₂.pt where
  hom := E₂.isEnd.lift E₁.wedge
  inv := E₁.isEnd.lift E₂.wedge
  hom_inv_id := by
    have hId : 𝟙 E₁.pt = E₁.isEnd.lift E₁.wedge := by
      apply E₁.isEnd.uniq E₁.wedge (𝟙 E₁.pt)
      intro c
      exact IsLeftUnital.id_comp (E₁.wedge.app c)
    have hComp : E₂.isEnd.lift E₁.wedge ≫ E₁.isEnd.lift E₂.wedge = E₁.isEnd.lift E₁.wedge := by
      apply E₁.isEnd.uniq E₁.wedge
      intro c
      rw [IsAssociative.assoc]
      rw [E₁.isEnd.lift_comm]
      rw [E₂.isEnd.lift_comm]
    rw [hComp, ← hId]
  inv_hom_id := by
    have hId : 𝟙 E₂.pt = E₂.isEnd.lift E₂.wedge := by
      apply E₂.isEnd.uniq E₂.wedge (𝟙 E₂.pt)
      intro c
      exact IsLeftUnital.id_comp (E₂.wedge.app c)
    have hComp : E₁.isEnd.lift E₂.wedge ≫ E₂.isEnd.lift E₁.wedge = E₂.isEnd.lift E₂.wedge := by
      apply E₂.isEnd.uniq E₂.wedge
      intro c
      rw [IsAssociative.assoc]
      rw [E₂.isEnd.lift_comm]
      rw [E₁.isEnd.lift_comm]
    rw [hComp, ← hId]

end Monoidal.Limit
