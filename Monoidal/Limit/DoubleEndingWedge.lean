import Monoidal.Primitive
import Monoidal.Limit.Wedge

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.DoubleEndingWedge (Double Ending Wedges for Iterated Ends)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter IX.8 ("Iterated Ends and Limits", pp. 230–232).
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product

/-- A double ending wedge from `e : X` to `S : ((P × C)ᵒᵖ × (P × C)) ⥤ X`. -/
structure DoubleEndingWedge
    {P : Type u₁} [Category.{v₁} P]
    {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X]
    (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X) (e : X) where
  app (p : P) (c : C) : e ⟶ S.obj (op (p, c), (p, c))
  wedge_condition {p p' : P} {c c' : C} (f : p ⟶ p') (g : c ⟶ c') :
    app p c ≫ S.map (endingRightLeg (p, c) (⟨f, g⟩ : ProdHom P C (p, c) (p', c'))) =
    app p' c' ≫ S.map (endingLeftLeg (p', c') (⟨f, g⟩ : ProdHom P C (p, c) (p', c')))

/-- Universal property of a Double End. -/
structure IsDoubleEnd
    {P : Type u₁} [Category.{v₁} P]
    {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X]
    {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X} {e : X}
    (w : DoubleEndingWedge S e) where
  lift {e' : X} (w' : DoubleEndingWedge S e') : e' ⟶ e
  lift_comm {e' : X} (w' : DoubleEndingWedge S e') (p : P) (c : C) :
    lift w' ≫ w.app p c = w'.app p c
  uniq {e' : X} (w' : DoubleEndingWedge S e') (h : e' ⟶ e) :
    (∀ p : P, ∀ c : C, h ≫ w.app p c = w'.app p c) → h = lift w'

/-- The package of a Double End. -/
structure DoubleEndOf
    {P : Type u₁} [Category.{v₁} P]
    {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X]
    (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X) where
  pt : X
  wedge : DoubleEndingWedge S pt
  isEnd : IsDoubleEnd wedge

end Monoidal.Limit
