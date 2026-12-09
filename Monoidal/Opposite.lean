import Monoidal.Primitive

universe v u

/-!
# Monoidal.Opposite (Opposite Categories)

## Mathematical Role & Architecture
Given a category `C`, its opposite category `Cᵒᵖ` has the same objects,
but arrows reversed: an arrow `X ⟶ Y` in `Cᵒᵖ` is an arrow `Y.unop ⟶ X.unop` in `C`.

Under Phosphene Discrete Form Theory (DFT), the opposite category is synthesized
compositionally through the atomic categorical hierarchy:
`Quiver` ⟶ `HasId` ⟶ `HasComp` ⟶ `IsAssociative` ⟶ `IsLeftUnital` / `IsRightUnital` ⟶ `Category`.

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter II.2.
-/

namespace Monoidal

open Monoidal.Primitive

/-- Type wrapper for the opposite category. -/
structure Opposite (C : Type u) where
  unop : C

scoped postfix:max "ᵒᵖ" => Opposite

/-- Inject an object into the opposite category. -/
def op {C : Type u} (x : C) : Cᵒᵖ := ⟨x⟩

/-- An arrow `X ⟶ Y` in `Cᵒᵖ` is an underlying arrow `Y.unop ⟶ X.unop` in `C`. -/
structure OpHom (C : Type u) [Quiver.{v} C] (X Y : Cᵒᵖ) where
  unopHom : Y.unop ⟶ X.unop

instance (C : Type u) [Quiver.{v} C] : Quiver.{v} Cᵒᵖ where
  Hom X Y := OpHom C X Y

/-- Wrap an arrow `f : Y ⟶ X` in `C` as an arrow `op X ⟶ op Y` in `Cᵒᵖ`. -/
def opHom {C : Type u} [Quiver.{v} C] {X Y : C} (f : Y ⟶ X) : op X ⟶ op Y :=
  ⟨f⟩

instance (C : Type u) [Quiver.{v} C] [HasId.{v} C] : HasId.{v} Cᵒᵖ where
  id X := ⟨HasId.id X.unop⟩

instance (C : Type u) [Quiver.{v} C] [HasComp.{v} C] : HasComp.{v} Cᵒᵖ where
  comp f g := ⟨g.unopHom ≫ f.unopHom⟩

instance (C : Type u) [Quiver.{v} C] [HasComp.{v} C] [IsAssociative.{v} C] :
    IsAssociative.{v} Cᵒᵖ where
  assoc f g h := by
    dsimp [HasComp.comp]
    congr 1
    exact (IsAssociative.assoc h.unopHom g.unopHom f.unopHom).symm

instance (C : Type u) [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] [IsRightUnital.{v} C] :
    IsLeftUnital.{v} Cᵒᵖ where
  id_comp f := by
    dsimp [HasId.id, HasComp.comp]
    cases f
    dsimp
    congr 1
    exact IsRightUnital.comp_id _

instance (C : Type u) [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] [IsLeftUnital.{v} C] :
    IsRightUnital.{v} Cᵒᵖ where
  comp_id f := by
    dsimp [HasId.id, HasComp.comp]
    cases f
    dsimp
    congr 1
    exact IsLeftUnital.id_comp _

instance (C : Type u) [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] [IsLeftUnital.{v} C] [IsRightUnital.{v} C] :
    IsUnital.{v} Cᵒᵖ where

instance (C : Type u) [Category.{v} C] : Category.{v} Cᵒᵖ where

/-- Involution: `(Xᵒᵖ)ᵒᵖ ≅ X` at the level of underlying objects. -/
theorem unopOp {C : Type u} (x : C) : (op x).unop = x := rfl

end Monoidal
