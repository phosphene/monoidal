import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product.Basic

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Product.Bifunctor (Bifunctors and Partial Evaluations)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter II, §3, "Functors of Two Variables").
A bifunctor is a functor out of a product category $B : C \times D \⥤ E$.
-/

namespace Monoidal.Product

open Monoidal.Primitive
open Monoidal.Functor

/-- A Bifunctor is a functor out of a product category C × D into E. -/
def Bifunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (E : Type u₃) [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E] : Type (max u₁ v₁ u₂ v₂ u₃ v₃) :=
  (C × D) ⥤ E

/-- Partial functor B(-, Y) obtained by fixing the second argument in a bifunctor. -/
def fixSecond {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsLeftUnital.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    (B : Bifunctor C D E) (Y : D) : C ⥤ E where
  obj X := B.obj (X, Y)
  map {X X'} f := B.map (show (X, Y) ⟶ (X', Y) from ⟨f, 𝟙 Y⟩)
  map_id X := by
    have : (show (X, Y) ⟶ (X, Y) from ⟨𝟙 X, 𝟙 Y⟩) = 𝟙 (X, Y) := rfl
    rw [this, B.map_id]
  map_comp {X Y' Z} f g := by
    have : (show (X, Y) ⟶ (Z, Y) from ⟨f ≫ g, 𝟙 Y⟩) =
      (show (X, Y) ⟶ (Y', Y) from ⟨f, 𝟙 Y⟩) ≫ (show (Y', Y) ⟶ (Z, Y) from ⟨g, 𝟙 Y⟩) := by
      dsimp [HasComp.comp]
      rw [IsLeftUnital.id_comp (𝟙 Y)]
    rw [this, B.map_comp]

/-- Partial functor B(X, -) obtained by fixing the first argument in a bifunctor. -/
def fixFirst {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C] [IsLeftUnital.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    (B : Bifunctor C D E) (X : C) : D ⥤ E where
  obj Y := B.obj (X, Y)
  map {Y Y'} g := B.map (show (X, Y) ⟶ (X, Y') from ⟨𝟙 X, g⟩)
  map_id Y := by
    have : (show (X, Y) ⟶ (X, Y) from ⟨𝟙 X, 𝟙 Y⟩) = 𝟙 (X, Y) := rfl
    rw [this, B.map_id]
  map_comp {Y Y' Z} f g := by
    have : (show (X, Y) ⟶ (X, Z) from ⟨𝟙 X, f ≫ g⟩) =
      (show (X, Y) ⟶ (X, Y') from ⟨𝟙 X, f⟩) ≫ (show (X, Y') ⟶ (X, Z) from ⟨𝟙 X, g⟩) := by
      dsimp [HasComp.comp]
      rw [IsLeftUnital.id_comp (𝟙 X)]
    rw [this, B.map_comp]

end Monoidal.Product
