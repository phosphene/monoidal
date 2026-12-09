import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product

universe v u

/-!
# Monoidal.Coherence.Tensor (Tensor Bifunctor and Unit Object)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §1, p. 162),
a monoidal structure begins with a category $B$ equipped with:
- A binary multiplication bifunctor:
  $$\otimes : B \times B \⥤ B$$
- A distinguished unit object:
  $$e \in \text{Obj}(B)$$

In keeping with Phosphene atomic modularity, this module isolates the raw tensor data:
the bifunctorial tensor operation and the unit object, before any associator,
unitor, or coherence conditions are imposed.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product

/-- The operational data of a tensor product: a bifunctor `tensor : B × B ⥤ B`
and a distinguished unit object `unit : B`. -/
class HasTensor (B : Type u) [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] where
  tensor : (B × B) ⥤ B
  unit : B

/-- Object tensor product: `X ⊗ Y = HasTensor.tensor.obj (X, Y)`. -/
def tensorObj {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [h : HasTensor B]
    (X Y : B) : B :=
  h.tensor.obj (X, Y)

scoped infixr:70 " ⊗ " => tensorObj

/-- Diagrammatic notation for the monoidal unit object. -/
scoped notation "𝟙_M" => HasTensor.unit

/-- Action of tensor on morphisms: `f ⊗_hom g = tensor.map (f, g)`. -/
def tensorHom {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [h : HasTensor B]
    {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') : (X ⊗ Y) ⟶ (X' ⊗ Y') :=
  h.tensor.map (show (X, Y) ⟶ (X', Y') from ⟨f, g⟩)

scoped infixr:70 " ⊗_hom " => tensorHom

/-- Bifunctorial preservation of identity: `𝟙 X ⊗_hom 𝟙 Y = 𝟙 (X ⊗ Y)`. -/
theorem tensor_id {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [h : HasTensor B]
    (X Y : B) : (𝟙 X ⊗_hom 𝟙 Y) = 𝟙 (X ⊗ Y) := by
  change h.tensor.map (show (X, Y) ⟶ (X, Y) from ⟨𝟙 X, 𝟙 Y⟩) = 𝟙 (h.tensor.obj (X, Y))
  exact h.tensor.map_id (X, Y)

/-- Bifunctorial interchange law: `(f₁ ≫ f₂) ⊗_hom (g₁ ≫ g₂) = (f₁ ⊗_hom g₁) ≫ (f₂ ⊗_hom g₂)`. -/
theorem tensor_comp {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [h : HasTensor B]
    {X Y Z X' Y' Z' : B} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) (g₁ : X' ⟶ Y') (g₂ : Y' ⟶ Z') :
    (f₁ ≫ f₂) ⊗_hom (g₁ ≫ g₂) = (f₁ ⊗_hom g₁) ≫ (f₂ ⊗_hom g₂) := by
  have h_comp : (show (X, X') ⟶ (Z, Z') from ⟨f₁ ≫ f₂, g₁ ≫ g₂⟩) =
    (show (X, X') ⟶ (Y, Y') from ⟨f₁, g₁⟩) ≫ (show (Y, Y') ⟶ (Z, Z') from ⟨f₂, g₂⟩) := rfl
  change h.tensor.map (show (X, X') ⟶ (Z, Z') from ⟨f₁ ≫ f₂, g₁ ≫ g₂⟩) =
    h.tensor.map (show (X, X') ⟶ (Y, Y') from ⟨f₁, g₁⟩) ≫
    h.tensor.map (show (Y, Y') ⟶ (Z, Z') from ⟨f₂, g₂⟩)
  rw [h_comp]
  exact h.tensor.map_comp (show (X, X') ⟶ (Y, Y') from ⟨f₁, g₁⟩) (show (Y, Y') ⟶ (Z, Z') from ⟨f₂, g₂⟩)

/-- Left-whiskering composition: `(𝟙 X ⊗_hom g₁) ≫ (𝟙 X ⊗_hom g₂) = 𝟙 X ⊗_hom (g₁ ≫ g₂)`. -/
theorem tensor_comp_id_left {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    {X Y₁ Y₂ Y₃ : B} (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    (𝟙 X ⊗_hom (g₁ ≫ g₂)) = (𝟙 X ⊗_hom g₁) ≫ (𝟙 X ⊗_hom g₂) := by
  rw [← tensor_comp, IsLeftUnital.id_comp]

/-- Right-whiskering composition: `(f₁ ⊗_hom 𝟙 Y) ≫ (f₂ ⊗_hom 𝟙 Y) = (f₁ ≫ f₂) ⊗_hom 𝟙 Y`. -/
theorem tensor_comp_id_right {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    {X₁ X₂ X₃ Y : B} (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) :
    ((f₁ ≫ f₂) ⊗_hom 𝟙 Y) = (f₁ ⊗_hom 𝟙 Y) ≫ (f₂ ⊗_hom 𝟙 Y) := by
  rw [← tensor_comp, IsLeftUnital.id_comp]

end Monoidal.Coherence
