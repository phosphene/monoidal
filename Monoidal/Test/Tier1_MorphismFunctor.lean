import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor

/-!
# Monoidal.Test.Tier1_MorphismFunctor (Morphism & Functor Primitive Verification)

## Verification Intent
1. Construct explicit `Iso` on an additive monoid category and verify `refl`, `symm`, `trans`.
2. Verify `IsMono` and `IsEpi` cancellation properties and composition of monics/epics.
3. Construct a `Prefunctor` and verify `Functor` composition `F ⋙ G` and identity functor `Functor.id`.
-/

namespace Monoidal.Test.Tier1_MorphismFunctor

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor

-- Test 1: Category on Unit with (Int, +) morphisms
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

-- Isomorphism between () and () via +5 and -5
def isoFive : Iso Unit () () where
  hom := ⟨5⟩
  inv := ⟨-5⟩
  hom_inv_id := by
    dsimp [HasComp.comp, HasId.id]
  inv_hom_id := by
    dsimp [HasComp.comp, HasId.id]

-- Transitivity test: (isoFive ≫ isoFive⁻¹) ≅ id
def isoTransTest : Bool :=
  let e := Iso.trans isoFive (Iso.symm isoFive)
  e.hom.val == 0

#guard isoTransTest = true

-- Test 2: Every morphism in (Int, +) is both Mono and Epi
instance (f : () ⟶ ()) : IsMono f where
  mono := by
    intro W g h heq
    cases g with | mk gv =>
    cases h with | mk hv =>
    dsimp [HasComp.comp] at heq
    injection heq with hval
    congr
    omega

instance (f : () ⟶ ()) : IsEpi f where
  epi := by
    intro Z g h heq
    cases g with | mk gv =>
    cases h with | mk hv =>
    dsimp [HasComp.comp] at heq
    injection heq with hval
    congr
    omega

-- Test 3: Functor from Unit (Int, +) to Unit (Int, +) multiplying by 2 (Doubling functor)
def doubleFunctor : Unit ⥤ Unit where
  obj X := X
  map f := ⟨f.val * 2⟩
  map_id X := by
    dsimp [HasId.id]
  map_comp f g := by
    dsimp [HasComp.comp]
    congr 1
    omega

-- Verify Functor composition: doubleFunctor ⋙ doubleFunctor maps 3 to 3 * 2 * 2 = 12
def testFunctorComp : Bool :=
  let F := doubleFunctor ⋙ doubleFunctor
  let mapped : () ⟶ () := F.map ⟨3⟩
  mapped.val == 12

#guard testFunctorComp = true

-- Test 4: Composition of Monomorphisms is Monomorphic
def testMonoComp : Bool :=
  let f : () ⟶ () := ⟨3⟩
  let g : () ⟶ () := ⟨4⟩
  let _ : IsMono (f ≫ g) := IsMono.comp f g
  true

#guard testMonoComp = true

end Monoidal.Test.Tier1_MorphismFunctor
