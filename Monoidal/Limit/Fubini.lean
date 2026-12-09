import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Limit.Wedge
import Monoidal.Limit.DoubleEndingWedge

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.Fubini (Iterated Ends & Fubini Isomorphism)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*,
Chapter IX.8 ("Iterated Ends and Limits", pp. 230–232).
-/

namespace Monoidal.Limit

open Monoidal.Primitive
open Monoidal.Morphism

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
