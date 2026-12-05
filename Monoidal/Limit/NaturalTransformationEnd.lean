import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge
import Monoidal.Limit.End

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.NaturalTransformationEnd (End of Natural Transformations)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter IX.7 ("Ends with Parameters", Proposition 1, p. 228).
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open Monoidal.Opposite

/-- The composite wedge of `w : EndingWedge S e` with a natural transformation `γ : S ⟹ S'`. -/
def compEndingWedgeNatTrans
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S S' : (Cᵒᵖ × C) ⥤ X} {e : X}
    (w : EndingWedge S e) (γ : S ⟹ S') : EndingWedge S' e where
  app c := w.app c ≫ γ.app (op c, c)
  wedge_condition {b c} f := by
    have natRight := γ.naturality (endingRightLeg b f)
    have natLeft := γ.naturality (endingLeftLeg c f)
    have wCond := w.wedge_condition f
    rw [IsAssociative.assoc]
    rw [← natRight]
    rw [← IsAssociative.assoc]
    rw [wCond]
    rw [IsAssociative.assoc]
    rw [natLeft]
    rw [← IsAssociative.assoc]

/-- The unique morphism between ends induced by a natural transformation `γ : S ⟹ S'` (Mac Lane IX.7.1). -/
def mapEnd
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S S' : (Cᵒᵖ × C) ⥤ X}
    (E : EndOf S) (E' : EndOf S') (γ : S ⟹ S') : E.pt ⟶ E'.pt :=
  E'.isEnd.lift (compEndingWedgeNatTrans E.wedge γ)

theorem mapEnd_comm
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S S' : (Cᵒᵖ × C) ⥤ X}
    (E : EndOf S) (E' : EndOf S') (γ : S ⟹ S') (c : C) :
    mapEnd E E' γ ≫ E'.wedge.app c = E.wedge.app c ≫ γ.app (op c, c) :=
  E'.isEnd.lift_comm (compEndingWedgeNatTrans E.wedge γ) c

theorem mapEnd_uniq
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S S' : (Cᵒᵖ × C) ⥤ X}
    (E : EndOf S) (E' : EndOf S') (γ : S ⟹ S')
    (h : E.pt ⟶ E'.pt)
    (hComm : ∀ c : C, h ≫ E'.wedge.app c = E.wedge.app c ≫ γ.app (op c, c)) :
    h = mapEnd E E' γ :=
  E'.isEnd.uniq (compEndingWedgeNatTrans E.wedge γ) h hComm

end Monoidal.Limit
