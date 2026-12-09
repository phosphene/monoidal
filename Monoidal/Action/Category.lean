import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.InternalMonoid
import Monoidal.Action.Basic
import Monoidal.Action.Morphism

universe v u

/-!
# Monoidal.Action.Category (The Category M-LAct and Forgetful Functor)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §4, p. 174).
Category of left modules/actions $M\text{-}\mathbf{LAct}$ and forgetful functor $U$.
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Coherence
open Monoidal.InternalMonoid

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
