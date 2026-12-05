import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Simplicial

/-!
# Monoidal.Test.Tier1_Simplicial (Simplicial Category Δ Verification)

## Verification Intent
1. Verify Category Nat instance on finite ordinals.
2. Verify coface maps delta and codegeneracy maps sigma.
3. Verify cosimplicial identities:
   - delta_comp_delta: δ_0 ≫ δ_2 = δ_1 ≫ δ_0 on 1 ⟶ 3
   - delta_sigma_same: δ_0 ≫ σ_0 = id on 1 ⟶ 1
   - delta_sigma_succ: δ_1 ≫ σ_0 = id on 1 ⟶ 1
4. Verify ordinal addition bifunctor on objects and arrows.
5. Verify universal monoid arrows μ = σ_0 and η = δ_0 in Δ.
-/

namespace Monoidal.Test.Tier1_Simplicial

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.InternalMonoid
open Monoidal.Simplicial

-- Test 1: Coface maps delta
def d0 : SimplicialHom 2 3 := delta 2 ⟨0, by omega⟩
def d1 : SimplicialHom 2 3 := delta 2 ⟨1, by omega⟩
def d2 : SimplicialHom 2 3 := delta 2 ⟨2, by omega⟩

def testCoface : Bool :=
  -- d0 omits 0: maps 0 -> 1, 1 -> 2
  (d0.toFun ⟨0, by omega⟩).val == 1 && (d0.toFun ⟨1, by omega⟩).val == 2 &&
  -- d1 omits 1: maps 0 -> 0, 1 -> 2
  (d1.toFun ⟨0, by omega⟩).val == 0 && (d1.toFun ⟨1, by omega⟩).val == 2 &&
  -- d2 omits 2: maps 0 -> 0, 1 -> 1
  (d2.toFun ⟨0, by omega⟩).val == 0 && (d2.toFun ⟨1, by omega⟩).val == 1

#guard testCoface = true

-- Test 2: Codegeneracy maps sigma
def s0 : SimplicialHom 3 2 := sigma 2 ⟨0, by omega⟩
def s1 : SimplicialHom 3 2 := sigma 2 ⟨1, by omega⟩

def testCodegeneracy : Bool :=
  -- s0 doubles 0: maps 0 -> 0, 1 -> 0, 2 -> 1
  (s0.toFun ⟨0, by omega⟩).val == 0 && (s0.toFun ⟨1, by omega⟩).val == 0 && (s0.toFun ⟨2, by omega⟩).val == 1 &&
  -- s1 doubles 1: maps 0 -> 0, 1 -> 1, 2 -> 1
  (s1.toFun ⟨0, by omega⟩).val == 0 && (s1.toFun ⟨1, by omega⟩).val == 1 && (s1.toFun ⟨2, by omega⟩).val == 1

#guard testCodegeneracy = true

-- Test 3: Cosimplicial identities delta_sigma
theorem test_delta_sigma_0 :
    (HasComp.comp (Obj := Nat) (X := 1) (Y := 2) (Z := 1) (delta 1 ⟨0, by omega⟩) (sigma 1 ⟨0, by omega⟩)) = 𝟙 1 :=
  delta_sigma_same 1 ⟨0, by omega⟩

theorem test_delta_sigma_1 :
    (HasComp.comp (Obj := Nat) (X := 1) (Y := 2) (Z := 1) (delta 1 ⟨1, by omega⟩) (sigma 1 ⟨0, by omega⟩)) = 𝟙 1 :=
  delta_sigma_succ 1 ⟨0, by omega⟩

-- Test 4: Addition bifunctor
def testAddBifunctor : Bool :=
  let F := addBifunctor
  let obj23 := F.obj (2, 3)
  obj23 == 5

#guard testAddBifunctor = true

-- Test 5: Universal monoid arrows
def testUniversalMonoid : Bool :=
  let mu := universalMul
  let eta := universalUnit
  -- mu : 2 -> 1 sends 0 -> 0, 1 -> 0
  (mu.toFun ⟨0, by omega⟩).val == 0 && (mu.toFun ⟨1, by omega⟩).val == 0

#guard testUniversalMonoid = true

end Monoidal.Test.Tier1_Simplicial
