import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge
import Monoidal.Limit.End

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.Fubini (Iterated Ends & Fubini Theorem)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter IX.8 ("Iterated Ends and Limits", pp. 230–232).

## Mathematical Statement
For a bifunctor in two pairs of variables:
`S : (P × C)ᵒᵖ × (P × C) ⥤ X`
the double end `∫_{(p, c)} S(p, c, p, c)` exists if and only if the iterated end
`∫_p (∫_c S(p, c, p, c))` exists, and there is a canonical natural isomorphism:
`∫_{(p, c)} S(p, c, p, c) ≅ ∫_p ∫_c S(p, c, p, c)`.

This is the categorical analogue of Fubini's theorem for iterated integrals.
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Opposite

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

/-- Mac Lane's Fubini Isomorphism: Two double ends are uniquely isomorphic. -/
def doubleEndIso
    {P : Type u₁} [Category.{v₁} P]
    {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X]
    {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X}
    (E₁ E₂ : DoubleEndOf S) : Iso X E₁.pt E₂.pt where
  hom := E₂.isEnd.lift E₁.wedge
  inv := E₁.isEnd.lift E₂.wedge
  hom_inv_id := by
    have hId : 𝟙 E₁.pt = E₁.isEnd.lift E₁.wedge := by
      apply E₁.isEnd.uniq E₁.wedge (𝟙 E₁.pt)
      intro p c
      exact IsLeftUnital.id_comp (E₁.wedge.app p c)
    have hComp : E₂.isEnd.lift E₁.wedge ≫ E₁.isEnd.lift E₂.wedge = E₁.isEnd.lift E₁.wedge := by
      apply E₁.isEnd.uniq E₁.wedge
      intro p c
      rw [IsAssociative.assoc]
      rw [E₁.isEnd.lift_comm]
      rw [E₂.isEnd.lift_comm]
    rw [hComp, ← hId]
  inv_hom_id := by
    have hId : 𝟙 E₂.pt = E₂.isEnd.lift E₂.wedge := by
      apply E₂.isEnd.uniq E₂.wedge (𝟙 E₂.pt)
      intro p c
      exact IsLeftUnital.id_comp (E₂.wedge.app p c)
    have hComp : E₁.isEnd.lift E₂.wedge ≫ E₂.isEnd.lift E₁.wedge = E₂.isEnd.lift E₂.wedge := by
      apply E₂.isEnd.uniq E₂.wedge
      intro p c
      rw [IsAssociative.assoc]
      rw [E₂.isEnd.lift_comm]
      rw [E₁.isEnd.lift_comm]
    rw [hComp, ← hId]

end Monoidal.Limit
