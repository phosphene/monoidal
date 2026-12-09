import Plausible

/-!
# Tests.Properties.Harness (Plausible Property-Based & Falsification Runner)

Provides two strict IO assertions for `lake test`:
- `assertPlausible`: asserts `Plausible.Testable.checkIO` succeeds across `numInst` samples.
- `assertFalsified`: asserts `Plausible.Testable.checkIO` actively refutes a false claim
  with a concrete counterexample (fails if `Plausible` fails to falsify).
-/

namespace Tests.Properties

open Plausible
open Plausible.Decorations

/-- Asserts that `p` passes `Plausible` randomized testing (deterministic seed for CI stability). -/
def assertPlausible (name : String) (p : Prop)
    (numInst : Nat := 100) (seed : Nat := 20261209)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let cfg : Configuration := { numInst := numInst, maxSize := 20, randomSeed := some seed, quiet := true }
  match ← Testable.checkIO p' cfg with
  | TestResult.success _ =>
    IO.println s!"  [PASS] Plausible ({name}): passed {numInst} samples."
  | TestResult.gaveUp n =>
    throw <| IO.userError s!"[PLAUSIBLE GAVE UP] {name}: gave up after {n} discarded samples."
  | TestResult.failure _ xs n =>
    throw <| IO.userError s!"[PLAUSIBLE FAIL] {name} refuted after {n} shrinks: {String.intercalate ", " xs}"

/-- Negative / falsification test: asserts that `Plausible` finds a counterexample to `p`. -/
def assertFalsified (name : String) (p : Prop)
    (numInst : Nat := 100) (seed : Nat := 20261209)
    (p' : DecorationsOf p := by mk_decorations) [Testable p'] : IO Unit := do
  let cfg : Configuration := { numInst := numInst, maxSize := 20, randomSeed := some seed, quiet := true }
  match ← Testable.checkIO p' cfg with
  | TestResult.failure _ xs _ =>
    IO.println s!"  [PASS] Falsification ({name}): counterexample found ({String.intercalate "; " xs})."
  | TestResult.success _ =>
    throw <| IO.userError s!"[FALSIFICATION FAIL] {name}: expected counterexample, but Plausible reported success!"
  | TestResult.gaveUp n =>
    throw <| IO.userError s!"[FALSIFICATION GAVE UP] {name}: gave up after {n} samples."

end Tests.Properties
