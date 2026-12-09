import Lean
import Plausible
import Monoidal
import Tests.Audit.Hygiene
import Tests.Audit.ModuleGraph
import Tests.Audit.Syntax
import Tests.Audit.Axioms
import Tests.Audit.Lint
import Tests.API.MonoidalAPI
import Tests.Diamonds
import Tests.Models.Independence
import Tests.Tactics.MicroTactics
import Tests.Compute.GroundCompute
import Tests.Compute.CoherenceCompute
import Tests.Compute.SimplicialCompute
import Tests.Compute.LimitCompute
import Tests.Properties.MonoidalProps
import Tests.Properties.Falsification

open Lean Phosphene.Audit Tests.Compute Tests.Properties Tests.Tactics

def loadConfig : IO Plausible.Configuration := do
  let seedOpt ← IO.getEnv "LEAN_TEST_SEED"
  let seed := seedOpt.bind String.toNat? |>.getD 20261209
  return { numInst := 100, maxSize := 20, randomSeed := some seed, quiet := true }

def main : IO UInt32 := do
  try
    IO.println "================================================================"
    IO.println "=== PHOSPHENE MONOIDAL 5-LAYER NATIVE LAKE 5.0 VERIFICATION ==="
    IO.println "================================================================"

    -- Layer 1: Static & Kernel-Introspected Audits
    IO.println "=== [Layer 1] Static & Kernel-Introspected Audits ==="
    auditSourceTree "Monoidal" (maxLines := some 90)
    auditSourceTree "Tests" (maxLines := none)
    auditModuleGraph
    auditScopedSyntax
    auditMonoidalAxioms (enforceComputable := true)
    IO.println "  [PASS] Lint: Batteries #lint- (7 linters) verified at compile time."

    -- Layer 2: Computable Concrete Oracles
    IO.println "=== [Layer 2] Computable Concrete Oracles ==="
    runGroundComputeOracles
    runCoherenceComputeOracles
    runSimplicialComputeOracles
    runLimitComputeOracles

    -- Layer 3a: Plausible Atomic Laws & Randomized Property Suites
    IO.println "=== [Layer 3a] Plausible Atomic Laws & Property Suites ==="
    let cfg ← loadConfig
    runPlausiblePropertySuites cfg

    -- Layer 3b: Plausible Active Counterexample Falsification
    IO.println "=== [Layer 3b] Plausible Active Counterexample Falsification ==="
    runFalsificationSuites

    -- Layer 4: Micro-Tactics Kernel Expr, Independence Models, Diamonds & API
    IO.println "=== [Layer 4] Micro-Tactics, Independence Models, Diamonds & API ==="
    verifyMicroTacticsKernelExpr
    IO.println "  [PASS] Independence: all 7 separating counter-models verified in kernel."
    IO.println "  [PASS] Diamonds: all 7 defeq diamond probes verified under 20k heartbeats."
    IO.println "  [PASS] API: public surface across Tiers I-VI verified at compile time."

    IO.println "================================================================"
    IO.println "=== ALL 5 PHOSPHENE MONOIDAL DFT LAYERS VERIFIED NATIVELY    ==="
    IO.println "================================================================"
    return 0
  catch e =>
    IO.eprintln s!"[FATAL] Verification Failure: {e}"
    return 1
