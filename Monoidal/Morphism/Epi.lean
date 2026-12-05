import Monoidal.Primitive

universe v u

/-!
# Monoidal.Morphism.Epi (Epimorphisms / Pre-Composition Surjections)

## Mathematical Specification
In a quiver equipped with composition (`HasComp`), a morphism `f : X ⟶ Y`
is an **epimorphism** (or epic) if it is right-cancellable under pre-composition:
  `∀ {Z : C} (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h`

This captures categorical surjectivity without reference to underlying elements.
Crucially, it requires ONLY `[Quiver C] [HasComp C]`. It does not require identities.
-/

namespace Monoidal.Morphism

open Monoidal.Primitive

/-- A morphism `f : X ⟶ Y` is epic if `f ≫ g = f ≫ h → g = h`. -/
class IsEpi {C : Type u} [Quiver.{v} C] [HasComp.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  epi : ∀ {Z : C} (g h : Y ⟶ Z), f ≫ g = f ≫ h → g = h

/-- Composition of two epimorphisms is an epimorphism (requires associativity). -/
theorem IsEpi.comp {C : Type u} [Quiver.{v} C] [HasComp.{v} C] [IsAssociative.{v} C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsEpi f] [hg : IsEpi g] : IsEpi (f ≫ g) where
  epi := by
    intro Z u v huv
    -- f ≫ (g ≫ u) = f ≫ (g ≫ v)
    rw [IsAssociative.assoc f g u, IsAssociative.assoc f g v] at huv
    have h_cancel_f := hf.epi (g ≫ u) (g ≫ v) huv
    exact hg.epi u v h_cancel_f

end Monoidal.Morphism
