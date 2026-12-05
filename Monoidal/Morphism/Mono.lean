import Monoidal.Primitive

universe v u

/-!
# Monoidal.Morphism.Mono (Monomorphisms / Post-Composition Injections)

## Mathematical Specification
In a quiver equipped with composition (`HasComp`), a morphism `f : X ⟶ Y`
is a **monomorphism** (or monic) if it is left-cancellable under post-composition:
  `∀ {W : C} (g h : W ⟶ X), g ≫ f = h ≫ f → g = h`

This captures categorical injectivity without reference to underlying elements.
Crucially, it requires ONLY `[Quiver C] [HasComp C]`. It does not require identities.
-/

namespace Monoidal.Morphism

open Monoidal.Primitive

/-- A morphism `f : X ⟶ Y` is monic if `g ≫ f = h ≫ f → g = h`. -/
class IsMono {C : Type u} [Quiver.{v} C] [HasComp.{v} C] {X Y : C} (f : X ⟶ Y) : Prop where
  mono : ∀ {W : C} (g h : W ⟶ X), g ≫ f = h ≫ f → g = h

/-- Composition of two monomorphisms is a monomorphism (requires associativity). -/
theorem IsMono.comp {C : Type u} [Quiver.{v} C] [HasComp.{v} C] [IsAssociative.{v} C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsMono f] [hg : IsMono g] : IsMono (f ≫ g) where
  mono := by
    intro W u v huv
    -- (u ≫ f) ≫ g = (v ≫ f) ≫ g
    rw [← IsAssociative.assoc u f g, ← IsAssociative.assoc v f g] at huv
    have h_cancel_g := hg.mono (u ≫ f) (v ≫ f) huv
    exact hf.mono u v h_cancel_g

end Monoidal.Morphism
