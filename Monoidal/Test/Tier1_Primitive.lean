import Monoidal.Primitive

/-!
# Monoidal.Test.Tier1_Primitive (Primitive Isolation & Tension Verification)

## Verification Intent
Demonstrate compile-time `#guard` verification of each isolated primitive:
1. `Quiver` data without composition or identities.
2. A `Semicategory` with associative composition but strictly NO identity elements (e.g. positive naturals under addition).
3. Provable absence of identities in the semicategory.
4. Synthesis of `Category` from primitives for a 1-object Monoid.
-/

namespace Monoidal.Test.Tier1_Primitive

open Monoidal.Primitive

-- Test 1: Minimal 2-node walking arrow quiver with no composition
inductive TwoNode where
  | A | B
  deriving DecidableEq

inductive WalkingArrow : TwoNode → TwoNode → Type 0 where
  | step : WalkingArrow .A .B
  deriving DecidableEq

instance : Quiver TwoNode where
  Hom := WalkingArrow

def testQuiverArrow : Bool :=
  (WalkingArrow.step : TwoNode.A ⟶ TwoNode.B) == WalkingArrow.step

#guard testQuiverArrow = true

-- Test 2: Semicategory without identities (Positive naturals under addition)
-- Objects: single dummy point Unit
-- Hom: Nat+ (represented by Nat with offset + 1)
-- Composition: (m + 1) + (n + 1) = (m + n + 1) + 1
structure PosNatHom (X Y : Unit) where
  val : Nat
  deriving DecidableEq

def posComp {X Y Z : Unit} (f : PosNatHom X Y) (g : PosNatHom Y Z) : PosNatHom X Z :=
  ⟨f.val + g.val + 1⟩

instance : Quiver Unit where
  Hom := PosNatHom

instance : HasComp Unit where
  comp := posComp

theorem posComp_assoc {W X Y Z : Unit} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := by
  dsimp [HasComp.comp, posComp]
  congr 1
  omega

instance : IsAssociative Unit where
  assoc := posComp_assoc

instance : Semicategory Unit where

-- In this semicategory, there exists NO identity element because
-- val + id + 1 = val implies id + 1 = 0, impossible in Nat.
theorem no_identity_exists : ¬ ∃ (e : () ⟶ ()), ∀ (f : () ⟶ ()), e ≫ f = f := by
  intro ⟨e, he⟩
  have h := he ⟨0⟩
  dsimp [HasComp.comp, posComp] at h
  injection h with hval
  omega

-- Guard verification that posComp on 2 and 3 produces 2 + 3 + 1 = 6
def testSemicategoryComp : Bool :=
  let f : () ⟶ () := ⟨2⟩
  let g : () ⟶ () := ⟨3⟩
  let fg : () ⟶ () := f ≫ g
  fg.val == 6

#guard testSemicategoryComp = true

-- Test 3: Synthesis into full Category for Monoid of Nat under addition
-- Using fixed concrete Unit type to avoid universe ambiguity
structure NatHom (X Y : Unit) where
  val : Nat
  deriving DecidableEq

instance : Quiver.{0, 0} Unit where
  Hom _ _ := NatHom () ()

instance : HasComp.{0, 0} Unit where
  comp f g := ⟨f.val + g.val⟩

instance : HasId.{0, 0} Unit where
  id _ := ⟨0⟩

instance : IsAssociative.{0, 0} Unit where
  assoc f g h := by
    dsimp [HasComp.comp]
    congr 1
    exact Nat.add_assoc f.val g.val h.val

instance : IsLeftUnital.{0, 0} Unit where
  id_comp f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1
    exact Nat.zero_add f.val

instance : IsRightUnital.{0, 0} Unit where
  comp_id f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1

instance : IsUnital.{0, 0} Unit where

instance : Category.{0, 0} Unit where

def testCategoryIdentity : Bool :=
  let idZero : () ⟶ () := 𝟙 ()
  let step : () ⟶ () := ⟨5⟩
  let left : () ⟶ () := idZero ≫ step
  let right : () ⟶ () := step ≫ idZero
  (left.val == step.val) && (right.val == step.val)

#guard testCategoryIdentity = true

end Monoidal.Test.Tier1_Primitive
