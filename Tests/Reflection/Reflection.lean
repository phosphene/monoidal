import Monoidal.Primitive
import Monoidal.Coherence
import Monoidal.Preorder

/-!
# Tests.Reflection.Reflection (Compile-Time #guard Unit Suite for Thin Categories)
-/

namespace Tests.Reflection

open Monoidal
open Monoidal.Primitive
open Monoidal.Coherence

instance : Preorder Nat where
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans

-- Verify ThinCategory instance on Nat with <=
instance : OrderedMonoid Nat where
  mul x y := x + y
  one := 0
  mul_le_mul {_ _ _ _} h1 h2 := Nat.add_le_add h1 h2
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

def testAssociator : Bool :=
  let iso := HasAssociator.associator (B := Nat) 1 2 3
  have _h : 1 + (2 + 3) ≤ (1 + 2) + 3 := iso.hom.leVal
  decide (1 + (2 + 3) ≤ (1 + 2) + 3)

#guard testAssociator = true

end Tests.Reflection
