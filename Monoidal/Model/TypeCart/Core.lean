import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor

universe u

/-!
# Monoidal.Model.TypeCart.Core (Bundled Cartesian Category of Types)

Packages `carrier : Type u` into a single-parameter bundled object `TypeObj` with `CoeSort`,
avoiding global `Quiver (Type u)` pollution while providing a genuinely **non-strict**
Cartesian monoidal category (`×`, `PUnit`).
-/

namespace Monoidal.Model.TypeCart

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Bundled object in the Cartesian category of types (single-parameter with `CoeSort`). -/
structure TypeObj : Type (u + 1) where
  carrier : Type u

instance : CoeSort TypeObj.{u} (Type u) where
  coe X := X.carrier

instance : Quiver.{u, u + 1} TypeObj.{u} where
  Hom X Y := X.carrier → Y.carrier

instance : HasId.{u, u + 1} TypeObj.{u} where
  id _ := fun x => x

instance : HasComp.{u, u + 1} TypeObj.{u} where
  comp f g := fun x => g (f x)

instance : IsAssociative.{u, u + 1} TypeObj.{u} where
  assoc _ _ _ := rfl

instance : IsLeftUnital.{u, u + 1} TypeObj.{u} where
  id_comp _ := rfl

instance : IsRightUnital.{u, u + 1} TypeObj.{u} where
  comp_id _ := rfl

instance : IsUnital.{u, u + 1} TypeObj.{u} where
instance : Category.{u, u + 1} TypeObj.{u} where

/-- Cartesian product bifunctor `× : TypeObj × TypeObj ⥤ TypeObj`. -/
def cartTensor : (TypeObj.{u} × TypeObj.{u}) ⥤ TypeObj.{u} where
  obj p := ⟨p.1.carrier × p.2.carrier⟩
  map f := fun x => (f.fst x.1, f.snd x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : HasTensor.{u, u + 1} TypeObj.{u} where
  tensor := cartTensor
  unit := ⟨PUnit⟩

end Monoidal.Model.TypeCart
