import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Action.Basic

universe v u

/-!
# Monoidal.Action.Morphism (Morphisms of Monoid Actions / Module Homomorphisms)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §4, p. 174):
"A morphism $f : \nu \to \nu'$ of left actions of $c$ is an arrow $f : a \to a'$ in $\mathcal{B}$
such that:
$$\nu' \circ (1_c \otimes f) = f \circ \nu : c \otimes a \to a'$$
With these morphisms as arrows, the left actions $\nu$ for a fixed monoid $c$ form
a category $c\text{-}\mathbf{LAct}$."
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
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
    -- (1 ⊗ (f ≫ g)) ≫ act3 = act1 ≫ (f ≫ g)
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
  cases f; cases g
  congr

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    Quiver (LeftAction M) where
  Hom := LeftActionHom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    HasId (LeftAction M) where
  id := LeftActionHom.id

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    HasComp (LeftAction M) where
  comp := LeftActionHom.comp

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    IsAssociative (LeftAction M) where
  assoc f g h := by
    apply LeftActionHom.ext
    exact IsAssociative.assoc f.hom g.hom h.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    IsLeftUnital (LeftAction M) where
  id_comp f := by
    apply LeftActionHom.ext
    exact IsLeftUnital.id_comp f.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    IsRightUnital (LeftAction M) where
  comp_id f := by
    apply LeftActionHom.ext
    exact IsRightUnital.comp_id f.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    IsUnital (LeftAction M) where

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    Category (LeftAction M) where

/-- The forgetful functor cLact ⥤ B sending ⟨ν : c ⊗ a → a⟩ ↦ a (Mac Lane CWM VII.4, p. 174). -/
def forget {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : (LeftAction M) ⥤ B where
  obj A := A.carrier
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

end Monoidal.Action
