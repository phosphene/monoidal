import Monoidal.Primitive

universe v u

/-!
# Monoidal.Morphism.Iso (Isomorphisms / Invertible Morphisms)

## Mathematical Specification
In any structure equipped with identity morphisms (`HasId`) and composition (`HasComp`),
an isomorphism between objects `X` and `Y` consists of:
- A forward morphism `hom : X ⟶ Y`.
- An inverse morphism `inv : Y ⟶ X`.
- Proof of left inverse: `hom ≫ inv = 𝟙 X`.
- Proof of right inverse: `inv ≫ hom = 𝟙 Y`.

Crucially, this is defined on `[Quiver C] [HasId C] [HasComp C]`, meaning it does NOT
presuppose full associativity or unitality axioms to be well-formed as a datum.
-/

namespace Monoidal.Morphism

open Monoidal.Primitive

/-- An isomorphism between two objects in a quiver with identity and composition. -/
structure Iso (C : Type u) [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] (X Y : C) where
  hom : X ⟶ Y
  inv : Y ⟶ X
  hom_inv_id : hom ≫ inv = 𝟙 X
  inv_hom_id : inv ≫ hom = 𝟙 Y

scoped infix:50 " ≅ " => Iso _

/-- The identity isomorphism on any object. -/
def Iso.refl {C : Type u} [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] [IsUnital.{v} C] (X : C) : Iso C X X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv_id := IsLeftUnital.id_comp (𝟙 X)
  inv_hom_id := IsLeftUnital.id_comp (𝟙 X)

/-- Symmetry / inverse of an isomorphism. -/
def Iso.symm {C : Type u} [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] {X Y : C} (e : Iso C X Y) : Iso C Y X where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Transitivity / composition of isomorphisms. Requires associativity to verify inverse laws. -/
def Iso.trans {C : Type u} [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C] [IsAssociative.{v} C] [IsUnital.{v} C]
    {X Y Z : C} (e1 : Iso C X Y) (e2 : Iso C Y Z) : Iso C X Z where
  hom := e1.hom ≫ e2.hom
  inv := e2.inv ≫ e1.inv
  hom_inv_id := by
    rw [IsAssociative.assoc]
    rw [← IsAssociative.assoc e2.hom e2.inv e1.inv]
    rw [e2.hom_inv_id]
    rw [IsLeftUnital.id_comp]
    exact e1.hom_inv_id
  inv_hom_id := by
    rw [IsAssociative.assoc]
    rw [← IsAssociative.assoc e1.inv e1.hom e2.hom]
    rw [e1.inv_hom_id]
    rw [IsLeftUnital.id_comp]
    exact e2.inv_hom_id

end Monoidal.Morphism
