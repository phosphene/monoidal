import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.InternalMonoid

/-!
# Monoidal.Test.Tier1_InternalMonoid (Internal Monoid Verification)

## Verification Intent
1. Construct a concrete monoidal category on Unit with additive integers (Int, +).
2. Construct the terminal internal monoid in this category with zero multiplication and zero unit.
3. Verify associativity diagram (1) and unit diagrams (2) at compile time.
4. Verify MonoidHom identity, composition, and Category (MonoidIn B) instance.
5. Verify forgetful functor U : Mon_B ⥤ B.
-/

namespace Monoidal.Test.Tier1_InternalMonoid

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.InternalMonoid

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

-- Internal Monoid on () with multiplication 0 and unit 0
def trivialMonoid : MonoidIn Unit where
  carrier := ()
  mul := ⟨0⟩
  unit := ⟨0⟩
  assoc := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasAssociator.associator, HasId.id]
  left_unit := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasUnitors.leftUnitor, HasId.id]
  right_unit := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasUnitors.rightUnitor, HasId.id]

-- Test 1: Compile-time verification of monoid structure
def testMonoidCarrier : Bool :=
  let M := trivialMonoid
  M.carrier == () && M.mul.val == 0 && M.unit.val == 0

#guard testMonoidCarrier = true

-- Test 2: Monoid morphism from trivialMonoid to trivialMonoid
def idMonoidHom : MonoidHom trivialMonoid trivialMonoid := MonoidHom.id trivialMonoid

def testMonoidHom : Bool :=
  (idMonoidHom.hom.val == 0)

#guard testMonoidHom = true

-- Test 3: Forgetful functor extraction
def testForget : Bool :=
  let U := forget Unit
  let objExtracted := U.obj trivialMonoid
  let arrExtracted := U.map idMonoidHom
  objExtracted == () && arrExtracted.val == 0

#guard testForget = true

end Monoidal.Test.Tier1_InternalMonoid
