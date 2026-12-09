import Monoidal.Ground.Algebra.Monoid
import Monoidal.Return.SimplexCat
import Monoidal.Return.UniversalMonoid
import Monoidal.Return.MonoidCat

/-!
# Tests.Compute.SimplicialCompute (Layer 2 Simplicial Δ & Internal Monoid Oracles)

Executes:
- `Simplex` monoidal associator/unitors/pentagon/triangle on concrete ordinal dimensions
- `universalMonoid` (`⟨1, σ_0, δ_0⟩` in `Simplex`) associativity and unit laws
- `MonoidCat` ↔ `MonoidIn TypeObj` computable round-trip on `(Nat, +, 0)`
-/

namespace Tests.Compute

open Monoidal.Ground.Algebra
open Monoidal.Ground.Ordinal
open Monoidal.Primitive
open Monoidal.Coherence
open Monoidal.InternalMonoid
open Monoidal.Return

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"[COMPUTE FAIL] {label}"

private def natAddMonoid : MonoidCat.{0} where
  carrier := Nat
  str := {
    mul := (· + ·)
    one := 0
    mul_assoc := Nat.add_assoc
    one_mul := Nat.zero_add
    mul_one := Nat.add_zero
  }

def runSimplicialComputeOracles : IO Unit := do
  -- 1. Simplex monoidal Pentagon & Triangle on concrete dimensions
  for a in [0, 1, 2] do
    for b in [0, 1, 2] do
      for c in [0, 1, 2] do
        let sa : Simplex := ⟨a⟩; let sb : Simplex := ⟨b⟩; let sc : Simplex := ⟨c⟩; let s1 : Simplex := ⟨1⟩
        let triL : OrdMap (a + (0 + c)) (a + c) :=
          (HasAssociator.associator sa 𝟙_M sc).hom ≫
          ((HasUnitors.rightUnitor sa).hom ⊗_hom 𝟙 sc)
        let triR : OrdMap (a + (0 + c)) (a + c) :=
          𝟙 sa ⊗_hom (HasUnitors.leftUnitor sc).hom
        assertTrue "Simplex triangle" (triL == triR)
        let pL : OrdMap (a + (b + (c + 1))) (((a + b) + c) + 1) :=
          (𝟙 sa ⊗_hom (HasAssociator.associator sb sc s1).hom) ≫
          (HasAssociator.associator sa (sb ⊗ sc) s1).hom ≫
          ((HasAssociator.associator sa sb sc).hom ⊗_hom 𝟙 s1)
        let pR : OrdMap (a + (b + (c + 1))) (((a + b) + c) + 1) :=
          (HasAssociator.associator sa sb (sc ⊗ s1)).hom ≫
          (HasAssociator.associator (sa ⊗ sb) sc s1).hom
        assertTrue "Simplex pentagon" (pL == pR)

  -- 2. universalMonoid laws in Simplex
  let U := universalMonoid
  let assocL : OrdMap 3 1 :=
    (HasAssociator.associator U.carrier U.carrier U.carrier).hom ≫
    (U.mul ⊗_hom 𝟙 U.carrier) ≫ U.mul
  let assocR : OrdMap 3 1 := (𝟙 U.carrier ⊗_hom U.mul) ≫ U.mul
  assertTrue "universalMonoid assoc" (assocL == assocR)
  let lu : OrdMap 1 1 := (U.unit ⊗_hom 𝟙 U.carrier) ≫ U.mul
  let luR : OrdMap 1 1 := (HasUnitors.leftUnitor U.carrier).hom
  assertTrue "universalMonoid left_unit" (lu == luR)
  let ru : OrdMap 1 1 := (𝟙 U.carrier ⊗_hom U.unit) ≫ U.mul
  let ruR : OrdMap 1 1 := (HasUnitors.rightUnitor U.carrier).hom
  assertTrue "universalMonoid right_unit" (ru == ruR)

  -- 3. MonoidCat ↔ MonoidIn TypeObj round-trip execution on (Nat, +, 0)
  let mIn := catToMonoidIn natAddMonoid
  let mBack := monoidInToCat mIn
  let sumPair : Nat := mIn.mul ((17 : Nat), (25 : Nat))
  let oneBack : Nat := mBack.str.one
  let mulBack : Nat := mBack.str.mul (17 : Nat) (25 : Nat)
  assertTrue "MonoidIn TypeObj mul" (sumPair == 42)
  assertTrue "MonoidCat round-trip unit" (oneBack == 0)
  assertTrue "MonoidCat round-trip mul" (mulBack == 42)

  IO.println "  [PASS] SimplicialCompute: 27 Simplex coherence checks, universalMonoid, and MonoidCat round-trip verified."

end Tests.Compute
