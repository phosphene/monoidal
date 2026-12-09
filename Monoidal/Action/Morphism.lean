import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.InternalMonoid
import Monoidal.Action.Basic

universe v u

/-!
# Monoidal.Action.Morphism (Morphisms of Left Actions)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §4, p. 174).
Equivariant morphisms between left actions $A \to A'$.
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- An equivariant morphism between left actions of a fixed monoid M. -/
structure LeftActionHom {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M : MonoidIn B} (A A' : LeftAction M) where
  hom : A.carrier ⟶ A'.carrier
  equivariant : (𝟙 M.carrier ⊗_hom hom) ≫ A'.act = A.act ≫ hom

/-- Identity morphism of a left action. -/
def LeftActionHom.id {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M : MonoidIn B} (A : LeftAction M) : LeftActionHom A A where
  hom := 𝟙 A.carrier
  equivariant := by
    rw [tensor_id]
    rw [IsLeftUnital.id_comp, IsRightUnital.comp_id]

/-- Composition of equivariant morphisms of left actions. -/
def LeftActionHom.comp {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M : MonoidIn B} {A1 A2 A3 : LeftAction M}
    (f : LeftActionHom A1 A2) (g : LeftActionHom A2 A3) : LeftActionHom A1 A3 where
  hom := f.hom ≫ g.hom
  equivariant := by
    have : (𝟙 M.carrier ⊗_hom (f.hom ≫ g.hom)) =
      (𝟙 M.carrier ≫ 𝟙 M.carrier ⊗_hom (f.hom ≫ g.hom)) := by rw [IsLeftUnital.id_comp]
    rw [this, tensor_comp]
    rw [IsAssociative.assoc]
    rw [g.equivariant]
    rw [← IsAssociative.assoc (𝟙 M.carrier ⊗_hom f.hom)]
    rw [f.equivariant]
    rw [IsAssociative.assoc]

/-- Equality of left action morphisms is determined by underlying arrows. -/
theorem LeftActionHom.ext {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M : MonoidIn B} {A A' : LeftAction M}
    (f g : LeftActionHom A A') (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

end Monoidal.Action
