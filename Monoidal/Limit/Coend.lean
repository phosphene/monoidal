import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.Coend (Coends: Universal Starting Wedges)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter IX.6 ("Coends", pp. 226–228).

## Definition & Theorem
The definition of the **Coend** of a functor `S : Cᵒᵖ × C ⥤ X` is dual to that of an end.
A coend is a pair `⟨d, ζ⟩` consisting of an object `d : X` and a starting cowedge
`ζ : StartingCowedge S d`, universal among starting cowedges from `S` to a constant.

That is, for any cowedge `ζ' : StartingCowedge S d'`, there exists a unique arrow
`h : d ⟶ d'` such that `ζ.app c ≫ h = ζ'.app c` for all `c : C`.

We write:
`d = ∫^c S(c, c)`
-/

namespace Monoidal.Limit

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Product
open Monoidal.Opposite

/-- Universal property of a Coend (Mac Lane IX.6, p. 226). -/
structure IsCoend
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X} {d : X}
    (ζ : StartingCowedge S d) where
  desc {d' : X} (ζ' : StartingCowedge S d') : d ⟶ d'
  desc_comm {d' : X} (ζ' : StartingCowedge S d') (c : C) :
    ζ.app c ≫ desc ζ' = ζ'.app c
  uniq {d' : X} (ζ' : StartingCowedge S d') (h : d ⟶ d') :
    (∀ c : C, ζ.app c ≫ h = ζ'.app c) → h = desc ζ'

/-- The Coend of a bifunctor `S`, packaging the object, the universal cowedge, and its universality. -/
structure CoendOf
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    (S : (Cᵒᵖ × C) ⥤ X) where
  pt : X
  cowedge : StartingCowedge S pt
  isCoend : IsCoend cowedge

/-- Uniqueness of Coends up to unique isomorphism (Mac Lane IX.6). -/
def coendIso
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X}
    (D₁ D₂ : CoendOf S) : Iso X D₁.pt D₂.pt where
  hom := D₁.isCoend.desc D₂.cowedge
  inv := D₂.isCoend.desc D₁.cowedge
  hom_inv_id := by
    have hId : 𝟙 D₁.pt = D₁.isCoend.desc D₁.cowedge := by
      apply D₁.isCoend.uniq D₁.cowedge (𝟙 D₁.pt)
      intro c
      exact IsRightUnital.comp_id (D₁.cowedge.app c)
    have hComp : D₁.isCoend.desc D₂.cowedge ≫ D₂.isCoend.desc D₁.cowedge = D₁.isCoend.desc D₁.cowedge := by
      apply D₁.isCoend.uniq D₁.cowedge
      intro c
      rw [← IsAssociative.assoc]
      rw [D₁.isCoend.desc_comm]
      rw [D₂.isCoend.desc_comm]
    rw [hComp, ← hId]
  inv_hom_id := by
    have hId : 𝟙 D₂.pt = D₂.isCoend.desc D₂.cowedge := by
      apply D₂.isCoend.uniq D₂.cowedge (𝟙 D₂.pt)
      intro c
      exact IsRightUnital.comp_id (D₂.cowedge.app c)
    have hComp : D₂.isCoend.desc D₁.cowedge ≫ D₁.isCoend.desc D₂.cowedge = D₂.isCoend.desc D₂.cowedge := by
      apply D₂.isCoend.uniq D₂.cowedge
      intro c
      rw [← IsAssociative.assoc]
      rw [D₂.isCoend.desc_comm]
      rw [D₁.isCoend.desc_comm]
    rw [hComp, ← hId]

end Monoidal.Limit
