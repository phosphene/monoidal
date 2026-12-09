import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Basic
import Monoidal.InternalMonoid.Basic
import Monoidal.InternalMonoid.Morphism

universe v u

/-!
# Monoidal.InternalMonoid.Category (The Category Mon_B)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §3, p. 171).
Category of internal monoids $\mathbf{Mon}_{\mathcal{B}}$.
-/

namespace Monoidal.InternalMonoid

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

/-- Equality of monoid morphisms is determined by equality of underlying arrows in B. -/
theorem MonoidHom.ext {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M M' : MonoidIn B} (f g : MonoidHom M M') (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    Quiver (MonoidIn B) where
  Hom := MonoidHom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    HasId (MonoidIn B) where
  id := MonoidHom.id

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    HasComp (MonoidIn B) where
  comp := MonoidHom.comp

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    IsAssociative (MonoidIn B) where
  assoc f g h := by
    apply MonoidHom.ext
    exact IsAssociative.assoc f.hom g.hom h.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    IsLeftUnital (MonoidIn B) where
  id_comp f := by
    apply MonoidHom.ext
    exact IsLeftUnital.id_comp f.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    IsRightUnital (MonoidIn B) where
  comp_id f := by
    apply MonoidHom.ext
    exact IsRightUnital.comp_id f.hom

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    IsUnital (MonoidIn B) where

instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] :
    Category (MonoidIn B) where

end Monoidal.InternalMonoid
