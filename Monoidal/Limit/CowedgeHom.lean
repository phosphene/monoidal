import Monoidal.Primitive
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.CowedgeHom (Morphisms of Starting Cowedges)

## Conceptual Genealogy
Saunders Mac Lane (1971), *CWM*, Chapter IX.6 ("Coends", pp. 226–228).
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product

/-- Morphism of starting cowedges: an arrow in `X` commuting with cowedge components. -/
structure StartingCowedgeHom
    {C : Type u₁} [Category.{v₁} C]
    {X : Type u₂} [Category.{v₂} X]
    {S : (Cᵒᵖ × C) ⥤ X} {d₁ d₂ : X}
    (ζ₁ : StartingCowedge S d₁) (ζ₂ : StartingCowedge S d₂) where
  hom : d₁ ⟶ d₂
  comm (c : C) : ζ₁.app c ≫ hom = ζ₂.app c

end Monoidal.Limit
