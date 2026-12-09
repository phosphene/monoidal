import Monoidal.Model.Mat2
import Monoidal.Model.TypeCart.Monoidal
import Monoidal.Return.NatTransEnd
import Monoidal.Limit.Fubini

/-!
# Tests.Compute.LimitCompute (Layer 2 Opposite, NatTransEnd & Fubini Oracles)

Executes:
- Non-commutative `Mat2Obj` opposite composition reversal
- `natTransToWedge` ↔ `wedgeToNatTrans` concrete bijection on `TypeObj`
- `doubleEndSwapIso` on a concrete constant bifunctor into `TypeObj`
-/

namespace Tests.Compute

open Monoidal
open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open Monoidal.Limit
open Monoidal.Return
open Monoidal.Model.Mat2
open Monoidal.Model.TypeCart

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"[COMPUTE FAIL] {label}"

private def constNatFunctor : Mat2Obj ⥤ TypeObj.{0} where
  obj _ := ⟨Nat⟩
  map _ := fun x => x
  map_id _ := rfl
  map_comp _ _ := rfl

private def constBifunctor (A : TypeObj.{0}) :
    ((Mat2Obj × Mat2Obj)ᵒᵖ × (Mat2Obj × Mat2Obj)) ⥤ TypeObj.{0} where
  obj _ := A
  map _ := 𝟙 A
  map_id _ := rfl
  map_comp _ _ := rfl

private def constDoubleEnd (A : TypeObj.{0}) : DoubleEndOf (constBifunctor A) where
  pt := A
  wedge := { app := fun _ _ => 𝟙 A, wedge_condition := fun _ _ => rfl }
  isEnd := {
    lift := fun w => w.app .pt .pt
    lift_comm := fun _ _ _ => rfl
    uniq := fun _ _ h => h .pt .pt
  }

private def constSwapDoubleEnd (A : TypeObj.{0}) :
    DoubleEndOf (swapBifunctor (constBifunctor A)) where
  pt := A
  wedge := { app := fun _ _ => 𝟙 A, wedge_condition := fun _ _ => rfl }
  isEnd := {
    lift := fun w => w.app .pt .pt
    lift_comm := fun _ _ _ => rfl
    uniq := fun _ _ h => h .pt .pt
  }

def runLimitComputeOracles : IO Unit := do
  -- 1. Non-commutative Mat2Op reversal oracle
  let e0 : Mat2Obj.pt ⟶ Mat2Obj.pt := Mat2.e00
  let e1 : Mat2Obj.pt ⟶ Mat2Obj.pt := Mat2.e01
  let opComp : Mat2 := (opHom e0 ≫ opHom e1).unopHom
  let dirComp : Mat2 := e0 ≫ e1
  assertTrue "Mat2Op reverses composition" (opComp != dirComp)
  assertTrue "Mat2Op equals reversed Mat2.mul" (opComp == Mat2.mul Mat2.e01 Mat2.e00)

  -- 2. NatTransEnd computable round-trip oracle
  let α : constNatFunctor ⟹ constNatFunctor :=
    { app := fun _ => fun (x : Nat) => x + 1, naturality := fun _ => rfl }
  let w := natTransToWedge α
  let α' := wedgeToNatTrans w
  let natObj : TypeObj.{0} := ⟨Nat⟩
  let outNat : Nat := α'.app .pt (123 : Nat)
  assertTrue "NatTransEnd round-trip on Nat" (outNat == 124)

  -- 3. Fubini doubleEndSwapIso execution on constant bifunctor into TypeObj
  let E1 := constDoubleEnd natObj
  let E2 := constSwapDoubleEnd natObj
  let iso := doubleEndSwapIso E1 E2
  let swapped : Nat := iso.inv (iso.hom (99 : Nat))
  assertTrue "Fubini doubleEndSwapIso round-trip" (swapped == 99)

  IO.println "  [PASS] LimitCompute: Mat2Op reversal, NatTransEnd bijection, and Fubini swap oracle verified."

end Tests.Compute
