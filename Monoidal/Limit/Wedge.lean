import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Opposite

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.Wedge (Universal Wedges for Ends & Coends)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter IX.4 ("Diagonal Naturality", p. 219, diagrams (3) and (4)),
Chapter IX.5 ("Ends", pp. 222–226), and Chapter IX.6 ("Coends", pp. 226–228).

## Definition & Structure
- **Ending Wedge (`EndingWedge S e`):**
  A family of arrows `w_c : e ⟶ S(c, c)` such that for every arrow `f : b ⟶ c` in `C`,
  the following square commutes:
  ```text
            e ─────── w_c ───────> S(c, c)
            │                         │
           w_b                     S(fᵒᵖ, 1)
            v                         v
         S(b, b) ── S(1, f) ─────> S(b, c)
  ```
  `w_b ≫ S(1_b, f) = w_c ≫ S(fᵒᵖ, 1_c)`.

- **Starting Cowedge (`StartingCowedge S d`):**
  A family of arrows `ζ_c : S(c, c) ⟶ d` such that for every arrow `f : c ⟶ c'` in `C`,
  the following square (Mac Lane IX.4 (3)) commutes:
  ```text
       S(c', c) ── S(1, f) ─────> S(c', c')
          │                          │
       S(fᵒᵖ, 1)                   ζ_{c'}
          v                          v
       S(c, c) ─── ζ_c ────────────> d
  ```
  `S(fᵒᵖ, 1_c) ≫ ζ_c = S(1_{c'}, f) ≫ ζ_{c'}`.
-/

namespace Monoidal.Limit

open Monoidal.Primitive
open Monoidal.Product
open Monoidal.Opposite

/-- In `Cᵒᵖ × C`, arrow `(1_b, f) : (op b, b) ⟶ (op b, c)`. -/
def endingRightLeg {C : Type u₁} [Category.{v₁} C] (b : C) {c : C} (f : b ⟶ c) :
    ProdHom Cᵒᵖ C (op b, b) (op b, c) :=
  ⟨⟨HasId.id b⟩, f⟩

/-- In `Cᵒᵖ × C`, arrow `(fᵒᵖ, 1_c) : (op c, c) ⟶ (op b, c)`. -/
def endingLeftLeg {C : Type u₁} [Category.{v₁} C] {b : C} (c : C) (f : b ⟶ c) :
    ProdHom Cᵒᵖ C (op c, c) (op b, c) :=
  ⟨⟨f⟩, HasId.id c⟩

/-- An ending wedge from object `e` to bifunctor `S : Cᵒᵖ × C ⥤ X`.
    For each arrow `f : b ⟶ c`, `w_b ≫ S(1_b, f) = w_c ≫ S(fᵒᵖ, 1_c)`. -/
structure EndingWedge
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    (S : (Cᵒᵖ × C) ⥤ X) (e : X) where
  app (c : C) : e ⟶ S.obj (op c, c)
  wedge_condition {b c : C} (f : b ⟶ c) :
    app b ≫ S.map (endingRightLeg b f) =
    app c ≫ S.map (endingLeftLeg c f)

/-- In `Cᵒᵖ × C`, arrow `(fᵒᵖ, 1_c) : (op c', c) ⟶ (op c, c)`. -/
def cowedgeLeftStep {C : Type u₁} [Category.{v₁} C] {c c' : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c', c) (op c, c) :=
  ⟨⟨f⟩, HasId.id c⟩

/-- In `Cᵒᵖ × C`, arrow `(1_{c'}, f) : (op c', c) ⟶ (op c', c')`. -/
def cowedgeRightStep {C : Type u₁} [Category.{v₁} C] (c' : C) {c : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c', c) (op c', c') :=
  ⟨⟨HasId.id c'⟩, f⟩

/-- A starting cowedge from bifunctor `S : Cᵒᵖ × C ⥤ X` to object `d` (Mac Lane IX.4 (3)).
    For each arrow `f : c ⟶ c'`, `S(fᵒᵖ, 1_c) ≫ ζ_c = S(1_{c'}, f) ≫ ζ_{c'}`. -/
structure StartingCowedge
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    (S : (Cᵒᵖ × C) ⥤ X) (d : X) where
  app (c : C) : S.obj (op c, c) ⟶ d
  cowedge_condition {c c' : C} (f : c ⟶ c') :
    S.map (cowedgeLeftStep f) ≫ app c =
    S.map (cowedgeRightStep c' f) ≫ app c'

/-- Morphism of ending wedges: an arrow in `X` commuting with wedge components. -/
structure EndingWedgeHom
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X} {e₁ e₂ : X}
    (w₁ : EndingWedge S e₁) (w₂ : EndingWedge S e₂) where
  hom : e₁ ⟶ e₂
  comm (c : C) : hom ≫ w₂.app c = w₁.app c

/-- Morphism of starting cowedges: an arrow in `X` commuting with cowedge components. -/
structure StartingCowedgeHom
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X} {d₁ d₂ : X}
    (ζ₁ : StartingCowedge S d₁) (ζ₂ : StartingCowedge S d₂) where
  hom : d₁ ⟶ d₂
  comm (c : C) : ζ₁.app c ≫ hom = ζ₂.app c

end Monoidal.Limit
