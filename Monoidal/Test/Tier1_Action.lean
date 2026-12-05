import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Action

/-!
# Monoidal.Test.Tier1_Action (Monoid Actions and Modules Verification)

## Verification Intent
1. Construct monoidal category on Unit with additive (Int, +).
2. Construct trivial internal monoid M.
3. Construct LeftAction M and RightAction M.
4. Verify regular representations leftRegular and rightRegular.
5. Verify LeftActionHom identity, composition, and Category (LeftAction M).
6. Verify forgetful functor U : M-LAct ⥤ B.
-/

namespace Monoidal.Test.Tier1_Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.InternalMonoid
open Monoidal.Action

-- Category on Unit with (Int, +) morphisms
structure IntHom (X Y : Unit) where
  val : Int
  deriving DecidableEq

instance : Quiver.{0, 0} Unit where
  Hom _ _ := IntHom () ()

instance : HasComp.{0, 0} Unit where
  comp f g := ⟨f.val + g.val⟩

instance : HasId.{0, 0} Unit where
  id _ := ⟨0⟩

instance : IsAssociative.{0, 0} Unit where
  assoc _ _ _ := by dsimp [HasComp.comp]; congr 1; omega

instance : IsLeftUnital.{0, 0} Unit where
  id_comp _ := by dsimp [HasId.id, HasComp.comp]; congr 1; omega

instance : IsRightUnital.{0, 0} Unit where
  comp_id _ := by dsimp [HasId.id, HasComp.comp]; congr 1; omega

instance : IsUnital.{0, 0} Unit where

instance : Category.{0, 0} Unit where

def unitTensor : (Unit × Unit) ⥤ Unit where
  obj _ := ()
  map p := ⟨p.fst.val + p.snd.val⟩
  map_id _ := by dsimp [HasId.id]
  map_comp _ _ := by dsimp [HasComp.comp]; congr 1; omega

instance : HasTensor Unit where
  tensor := unitTensor
  unit := ()

instance : HasAssociator Unit where
  associator _ _ _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  naturality _ _ _ := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor]; congr 1; omega

instance : HasUnitors Unit where
  leftUnitor _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  rightUnitor _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  left_naturality _ := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasId.id]; congr 1; omega
  right_naturality _ := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasId.id]; congr 1; omega

-- Trivial monoid on ()
def trivialMonoid : MonoidIn Unit where
  carrier := ()
  mul := ⟨0⟩
  unit := ⟨0⟩
  assoc := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasAssociator.associator, HasId.id]
  left_unit := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasUnitors.leftUnitor, HasId.id]
  right_unit := by dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasUnitors.rightUnitor, HasId.id]

-- Test 1: Left and Right regular representations
def testRegular : Bool :=
  let L := leftRegular trivialMonoid
  let R := rightRegular trivialMonoid
  L.carrier == () && L.act.val == 0 && R.carrier == () && R.act.val == 0

#guard testRegular = true

-- Test 2: Morphisms of actions
def testActionHom : Bool :=
  let L := leftRegular trivialMonoid
  let idHom := LeftActionHom.id L
  idHom.hom.val == 0

#guard testActionHom = true

-- Test 3: Forgetful functor from cLact to B
def testForget : Bool :=
  let L := leftRegular trivialMonoid
  let U := forget trivialMonoid
  let carrierExtracted := U.obj L
  carrierExtracted == ()

#guard testForget = true

end Monoidal.Test.Tier1_Action
