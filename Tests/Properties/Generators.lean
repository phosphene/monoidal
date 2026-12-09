import Plausible
import Monoidal.Ground
import Monoidal.Model.BraidedZMod.Core
import Monoidal.Model.Mat2

/-!
# Tests.Properties.Generators (Plausible `Arbitrary` & `Shrinkable` Instances)

Provides `Shrinkable` and `Arbitrary` generators for Tier I ground types and concrete models:
`ZMod5`, `Mat2`, `Mat2Obj`, `BraidedObj`, `Word`, and `OrdMap 3 3`.
-/

namespace Tests.Properties

open Plausible
open Monoidal.Primitive
open Monoidal.Ground.Algebra
open Monoidal.Ground.Word
open Monoidal.Ground.Ordinal
open Monoidal.Model.BraidedZMod
open Monoidal.Model.Mat2

instance : Shrinkable ZMod5 where
  shrink a := if a.val == 0 then [] else [ZMod5.zero, ZMod5.ofNat (a.val / 2)]

instance : Arbitrary ZMod5 where
  arbitrary := do
    let k ← Arbitrary.arbitrary (α := Nat)
    return ZMod5.ofNat k

instance : Shrinkable Mat2 where
  shrink M :=
    (Shrinkable.shrink M.a00).map (fun x => { M with a00 := x }) ++
    (Shrinkable.shrink M.a01).map (fun x => { M with a01 := x }) ++
    (Shrinkable.shrink M.a10).map (fun x => { M with a10 := x }) ++
    (Shrinkable.shrink M.a11).map (fun x => { M with a11 := x })

instance : Arbitrary Mat2 where
  arbitrary := do
    return ⟨← Arbitrary.arbitrary, ← Arbitrary.arbitrary,
            ← Arbitrary.arbitrary, ← Arbitrary.arbitrary⟩

instance : Shrinkable Mat2Obj where shrink _ := []
instance : Arbitrary Mat2Obj where arbitrary := pure .pt
instance (X Y : Mat2Obj) : Shrinkable (X ⟶ Y) := inferInstanceAs (Shrinkable Mat2)
instance (X Y : Mat2Obj) : Arbitrary (X ⟶ Y) := inferInstanceAs (Arbitrary Mat2)
instance (X Y : Mat2Obj) : Repr (X ⟶ Y) := inferInstanceAs (Repr Mat2)
instance (X Y : Mat2Obj) : BEq (X ⟶ Y) := inferInstanceAs (BEq Mat2)

instance : Shrinkable BraidedObj where
  shrink b := if b.deg == 0 then [] else [⟨0⟩, ⟨b.deg / 2⟩]

instance : Arbitrary BraidedObj where
  arbitrary := do
    let k ← Arbitrary.arbitrary (α := Nat)
    return ⟨k % 8⟩

instance : Shrinkable Word where
  shrink
    | .unit => []
    | .var => [.unit]
    | .tensor u v => [u, v]

private def genWord : Nat → Plausible.Gen Word
  | 0 => do
    let b ← Arbitrary.arbitrary (α := Bool)
    return if b then .var else .unit
  | d + 1 => do
    let tag ← Arbitrary.arbitrary (α := Nat)
    match tag % 4 with
    | 0 => return .unit
    | 1 => return .var
    | _ =>
      let u ← genWord d
      let v ← genWord d
      return .tensor u v

instance : Arbitrary Word where
  arbitrary := genWord 3

/-- Wrapper for monotone maps `OrdMap 3 3` with `Repr`/`DecidableEq` for Plausible. -/
structure OrdMap3 where
  map : OrdMap 3 3
  deriving DecidableEq

instance : Repr OrdMap3 where
  reprPrec m _ :=
    let v0 := (m.map.toFun ⟨0, by decide⟩).val
    let v1 := (m.map.toFun ⟨1, by decide⟩).val
    let v2 := (m.map.toFun ⟨2, by decide⟩).val
    s!"OrdMap3({v0},{v1},{v2})"

private def mkOrdMap3 (a b c : Nat) : OrdMap3 :=
  let x := a % 3
  let y := max x (b % 3)
  let z := max y (c % 3)
  let hx : x < 3 := by omega
  let hy : y < 3 := by omega
  let hz : z < 3 := by omega
  ⟨{ toFun := fun i =>
       match i with
       | ⟨0, _⟩ => ⟨x, hx⟩
       | ⟨1, _⟩ => ⟨y, hy⟩
       | ⟨2, _⟩ => ⟨z, hz⟩
     monotone := fun {i j} hij => by
       match i, j with
       | ⟨0, _⟩, ⟨0, _⟩ => exact Nat.le_refl _
       | ⟨0, _⟩, ⟨1, _⟩ => dsimp only; omega
       | ⟨0, _⟩, ⟨2, _⟩ => dsimp only; omega
       | ⟨1, _⟩, ⟨1, _⟩ => exact Nat.le_refl _
       | ⟨1, _⟩, ⟨2, _⟩ => dsimp only; omega
       | ⟨2, _⟩, ⟨2, _⟩ => exact Nat.le_refl _
       | ⟨1, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
       | ⟨2, _⟩, ⟨0, _⟩ => dsimp only at hij; omega
       | ⟨2, _⟩, ⟨1, _⟩ => dsimp only at hij; omega }⟩

instance : Shrinkable OrdMap3 where
  shrink _ := [⟨OrdMap.id 3⟩]

instance : Arbitrary OrdMap3 where
  arbitrary := do
    let a ← Arbitrary.arbitrary (α := Nat)
    let b ← Arbitrary.arbitrary (α := Nat)
    let c ← Arbitrary.arbitrary (α := Nat)
    return mkOrdMap3 a b c

end Tests.Properties
