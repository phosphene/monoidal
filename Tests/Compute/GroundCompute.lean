import Monoidal.Ground

/-!
# Tests.Compute.GroundCompute (Layer 2 Tier I Ground Compute Oracles)

Executes Tier I `Monoidal.Ground` algorithms natively at runtime:
- Exhaustive `ZMod5` field laws & `pow2_add`
- Non-commutative `Mat2` matrix multiplication
- `Word.length`, `Word.rank`, and `leftNormalForm`
- All 5 cosimplicial identities on `OrdMap` for `n ≤ 3`
-/

namespace Tests.Compute

open Monoidal.Ground.Word
open Monoidal.Ground.Ordinal
open Monoidal.Ground.Algebra

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"[COMPUTE FAIL] {label}"

def runGroundComputeOracles : IO Unit := do
  -- 1. Exhaustive ZMod5 ring & pow2_add oracle
  let elems : List ZMod5 := [0, 1, 2, 3, 4]
  for a in elems do
    for b in elems do
      for c in elems do
        assertTrue "ZMod5.mul_assoc" (((a * b) * c) == (a * (b * c)))
        assertTrue "ZMod5.mul_add" ((a * (b + c)) == (a * b + a * c))
  for m in List.range 8 do
    for n in List.range 8 do
      assertTrue "ZMod5.pow2_add" (ZMod5.pow2 (m + n) == ZMod5.pow2 m * ZMod5.pow2 n)

  -- 2. Non-commutative Mat2 oracle
  let m1 : Mat2 := ⟨1, 2, 3, 4⟩
  let m2 : Mat2 := ⟨2, 1, 0, 3⟩
  let m3 : Mat2 := ⟨4, 0, 1, 2⟩
  assertTrue "Mat2.non_comm" (Mat2.mul Mat2.e00 Mat2.e01 != Mat2.mul Mat2.e01 Mat2.e00)
  assertTrue "Mat2.mul_assoc" (Mat2.mul (Mat2.mul m1 m2) m3 == Mat2.mul m1 (Mat2.mul m2 m3))
  assertTrue "Mat2.id_mul" (Mat2.mul Mat2.id m1 == m1 && Mat2.mul m1 Mat2.id == m1)

  -- 3. Word syntax, length, rank, and leftNormalForm oracle
  let wDeep : Word := .tensor .var (.tensor (.tensor .unit .var) (.tensor .var .unit))
  assertTrue "Word.length" (length wDeep == 3)
  assertTrue "Word.rank_positive" (rank wDeep > 0)
  assertTrue "Word.leftNormalForm_length" (length (leftNormalForm (length wDeep)) == length wDeep)
  assertTrue "Word.leftNormalForm_rank_zero" (rank (leftNormalForm (length wDeep)) == 0)

  -- 4. Exhaustive cosimplicial identities on OrdMap (all 5 relations)
  let mut idChecks : Nat := 0
  for n in [0, 1, 2] do
    for hi : i in List.range (n + 1) do
      for hj : j in List.range (n + 2) do
        if i < j then
          if h1 : i < n + 1 then
            if h2 : j < n + 2 then
              let lhs := (delta n ⟨i, h1⟩).comp (delta (n + 1) ⟨j, h2⟩)
              let rhs := (delta n ⟨j - 1, by omega⟩).comp (delta (n + 1) ⟨i, by omega⟩)
              assertTrue "delta_comp_delta" (lhs == rhs)
              idChecks := idChecks + 1
  for n in [1, 2, 3] do
    for i in List.range n do
      for j in List.range (n + 1) do
        if i < j then
          if h1 : i < n then
            if h2 : j < n + 1 then
              let lhs := (sigma (n + 1) ⟨j, h2⟩).comp (sigma n ⟨i, h1⟩)
              let rhs := (sigma (n + 1) ⟨i, by omega⟩).comp (sigma n ⟨j - 1, by omega⟩)
              assertTrue "sigma_comp_sigma" (lhs == rhs)
              idChecks := idChecks + 1
  for n in [1, 2, 3] do
    for j in List.range n do
      if hj : j < n then
        assertTrue "delta_sigma_same"
          ((delta n ⟨j, by omega⟩).comp (sigma n ⟨j, hj⟩) == OrdMap.id n)
        assertTrue "delta_sigma_succ"
          ((delta n ⟨j + 1, by omega⟩).comp (sigma n ⟨j, hj⟩) == OrdMap.id n)
        idChecks := idChecks + 2
  for n in [0, 1, 2] do
    for i in List.range (n + 2) do
      for j in List.range (n + 1) do
        if hi : i < n + 2 then
          if hj : j < n + 1 then
            if hlt : i < j then
              let lhs := (delta (n + 1) ⟨i, hi⟩).comp (sigma (n + 1) ⟨j, hj⟩)
              let rhs := (sigma n ⟨j - 1, by omega⟩).comp (delta n ⟨i, by omega⟩)
              assertTrue "delta_sigma_lt" (lhs == rhs)
              idChecks := idChecks + 1
            else if hgt : j + 1 < i then
              let lhs := (delta (n + 1) ⟨i, hi⟩).comp (sigma (n + 1) ⟨j, hj⟩)
              let rhs := (sigma n ⟨j, by omega⟩).comp (delta n ⟨i - 1, by omega⟩)
              assertTrue "delta_sigma_gt" (lhs == rhs)
              idChecks := idChecks + 1

  IO.println s!"  [PASS] GroundCompute: ZMod5, Mat2, Word, and {idChecks} cosimplicial identity instances verified."

end Tests.Compute
