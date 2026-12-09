import Monoidal.Ground.Algebra.Monoid
import Monoidal.Primitive
import Monoidal.InternalMonoid
import Monoidal.Model.TypeCart.Core
import Monoidal.Model.TypeCart.Monoidal

universe u

/-!
# Monoidal.Return.MonoidCat (Bundled `MonoidCat` with `CoeSort` & Meserve Return Bridge)

Packages `Ground.Algebra.AlgMonoid` into single-parameter bundled objects `MonoidCat`
with `CoeSort`, and establishes the explicit round-trip Meserve returnability equivalence
between internal monoids `MonoidIn TypeObj` and classical algebraic monoids `MonoidCat`.
-/

namespace Monoidal.Return

open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Coherence
open Monoidal.InternalMonoid
open Monoidal.Model.TypeCart

/-- Bundled single-parameter object of classical monoids with `CoeSort`. -/
structure MonoidCat : Type (u + 1) where
  carrier : Type u
  str : AlgMonoid carrier

instance : CoeSort MonoidCat.{u} (Type u) where coe M := M.carrier
instance (M : MonoidCat.{u}) : AlgMonoid M.carrier := M.str

instance : Quiver.{u, u + 1} MonoidCat.{u} where
  Hom M N := AlgMonoidHom M.carrier N.carrier
instance : HasId.{u, u + 1} MonoidCat.{u} where id M := AlgMonoidHom.id M.carrier
instance : HasComp.{u, u + 1} MonoidCat.{u} where comp f g := AlgMonoidHom.comp f g
instance : IsAssociative.{u, u + 1} MonoidCat.{u} where assoc _ _ _ := rfl
instance : IsLeftUnital.{u, u + 1} MonoidCat.{u} where id_comp _ := rfl
instance : IsRightUnital.{u, u + 1} MonoidCat.{u} where comp_id _ := rfl
instance : IsUnital.{u, u + 1} MonoidCat.{u} where
instance : Category.{u, u + 1} MonoidCat.{u} where

/-- Meserve Return: Restricting an internal monoid in `TypeObj` recovers a classical `MonoidCat`. -/
def monoidInToCat (M : MonoidIn TypeObj.{u}) : MonoidCat.{u} where
  carrier := M.carrier.carrier
  str := {
    mul := fun x y => M.mul (x, y)
    one := M.unit .unit
    mul_assoc := fun x y z => congrFun M.assoc (x, (y, z))
    one_mul := fun x => congrFun M.left_unit (.unit, x)
    mul_one := fun x => congrFun M.right_unit (x, .unit)
  }

/-- Ascent: Any bundled classical `MonoidCat` realizes an internal monoid `MonoidIn TypeObj`. -/
def catToMonoidIn (M : MonoidCat.{u}) : MonoidIn TypeObj.{u} where
  carrier := ⟨M.carrier⟩
  mul := fun p => M.str.mul p.1 p.2
  unit := fun _ => M.str.one
  assoc := funext fun ⟨x, ⟨y, z⟩⟩ => M.str.mul_assoc x y z
  left_unit := funext fun ⟨.unit, x⟩ => M.str.one_mul x
  right_unit := funext fun ⟨x, .unit⟩ => M.str.mul_one x

/-- Exact round-trip: `monoidInToCat (catToMonoidIn M) = M`. -/
theorem monoidIn_return_roundtrip (M : MonoidCat.{u}) :
    monoidInToCat (catToMonoidIn M) = M := by
  cases M with | mk c s => cases s; rfl

end Monoidal.Return
