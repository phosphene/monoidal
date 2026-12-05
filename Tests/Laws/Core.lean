import Plausible

namespace Phosphene.Testing

open Plausible Decorations

/-- Observational equality oracle for runtime property testing (Conal Elliott 2008,
    generalized to dependent hom-types in Lean 4). -/
class EqProp (α : Type u) where
  eqProp : α → α → Plausible.Gen Bool

instance [BEq α] : EqProp α where
  eqProp a b := pure (a == b)

/-- A single named property check executable by Plausible. -/
structure PropertyTest where
  name : String
  run  : Plausible.Configuration → IO Bool

/-- Flat, non-inheriting law bundle for a single typeclass stratum
    (Andrew Martin `quickcheck-classes` 2018). Zero shadow DAG traversal. -/
structure Laws where
  typeclass  : String
  properties : List PropertyTest

def checkProp (p : Prop)
    (cfg : Configuration := {})
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Bool := do
  match ← Testable.checkIO p' cfg with
  | .success .. => return true
  | .gaveUp ..  => return false
  | .failure .. => return false

def lawsCheck (laws : Laws) (cfg : Plausible.Configuration) : IO Bool := do
  IO.println s!"=== Checking Atomic Laws: {laws.typeclass} ==="
  let mut allPassed := true
  for prop in laws.properties do
    let pass ← prop.run cfg
    if pass then
      IO.println s!"  [PASS] {prop.name}"
    else
      IO.println s!"  [FAIL] {prop.name}"
      allPassed := false
  return allPassed

end Phosphene.Testing
