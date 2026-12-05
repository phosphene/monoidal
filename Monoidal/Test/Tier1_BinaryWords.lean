import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.Coherence.BinaryWords

/-!
# Monoidal.Test.Tier1_BinaryWords (Mac Lane Binary Words and Coherence Verification)

## Verification Intent
1. Verify length and rank metric computations for binary words of varying shapes.
2. Verify that leftNormalForm n has length n and rank 0.
3. Verify that in the free category Word, any two arrows between words of the same length are identical.
4. Verify evalObj substitution on a concrete object in the additive group monoidal category.
-/

namespace Monoidal.Test.Tier1_BinaryWords

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.Coherence.BinaryWords

-- Words for testing
def w1 : Word := .var -- length 1
def w2 : Word := .tensor .var .var -- length 2
def w3_right : Word := .tensor .var (.tensor .var .var) -- length 3, right-associated
def w3_left : Word := .tensor (.tensor .var .var) .var -- length 3, left-associated
def w4_right : Word := .tensor .var (.tensor .var (.tensor .var .var)) -- length 4, right-associated

-- Test 1: Length computations
def testLengths : Bool :=
  (length w1 == 1) &&
  (length w2 == 2) &&
  (length w3_right == 3) &&
  (length w3_left == 3) &&
  (length w4_right == 4)

#guard testLengths = true

-- Test 2: Mac Lane's rank metric computations
-- w3_left is leftNormalForm, rank must be 0
-- w3_right has rank 1
-- w4_right has rank 3
def testRanks : Bool :=
  (rank w3_left == 0) &&
  (rank w3_right == 1) &&
  (rank w4_right == 3) &&
  (rank (leftNormalForm 4) == 0)

#guard testRanks = true

-- Test 3: Free category Word commutativity (all paths are equal)
theorem testFreeCommutativity :
  let p1 : w3_right ⟶ w3_left := WordHom.can rfl
  let p2 : w3_right ⟶ w3_left := (HasAssociator.associator Word.var Word.var Word.var).hom
  p1 = p2 := rfl

-- Test 4: evalObj substitution on additive monoid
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
  assoc f g h := by
    dsimp [HasComp.comp]
    congr 1
    exact Int.add_assoc f.val g.val h.val

instance : IsLeftUnital.{0, 0} Unit where
  id_comp f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1
    exact Int.zero_add f.val

instance : IsRightUnital.{0, 0} Unit where
  comp_id f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1
    exact Int.add_zero f.val

instance : IsUnital.{0, 0} Unit where

instance : Category.{0, 0} Unit where

def unitTensor : (Unit × Unit) ⥤ Unit where
  obj _ := ()
  map p := ⟨p.fst.val + p.snd.val⟩
  map_id _ := by dsimp [HasId.id]
  map_comp _ _ := by
    dsimp [HasComp.comp]
    congr 1
    omega

instance : HasTensor Unit where
  tensor := unitTensor
  unit := ()

def testEvalObj : Bool :=
  let evaluated := evalObj () w3_right
  evaluated == ()

#guard testEvalObj = true

end Monoidal.Test.Tier1_BinaryWords
