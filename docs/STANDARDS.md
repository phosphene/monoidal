# Verification Standards & Design for Testability (DfT)

All contributions to `phosphene/monoidal` are verified natively by Lean 4 and Lake 5.0 via:

```bash
lake build Monoidal Tests && lake test
```

No `grep` heuristics or shell-script verification wrappers are permitted as test criteria. See [`docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](DESIGN_FOR_TESTABILITY_ARCHITECTURE.md) and [`docs/TESTING_DFT.md`](TESTING_DFT.md) for the full design rationale.

---

## The Five Native Verification Layers

### Layer 1: Static & Kernel-Introspected Audits (`Tests/Audit/`)
- **Hygiene (`Tests/Audit/Hygiene.lean`):** Valid UTF-8, zero stray control bytes, and strict **≤ 90-line micro-module cap** on every `.lean` file in `Monoidal/`.
- **Module Graph (`Tests/Audit/ModuleGraph.lean`):** Kernel-enforced Tier I `Monoidal.Ground` isolation (0 category imports), upward-only tier DAG, and zero external dependencies (`Batteries`, `Plausible`, `Aesop`, `Mathlib`) in `Monoidal`.
- **Lexical Modularity (`Tests/Audit/Syntax.lean`):** Introspects Lean's compiled `Parser.parserExtension`, `Elab.macroAttribute`, `Elab.Term.termElabAttribute`, and `Elab.Tactic.tacticElabAttribute` to verify **0 unscoped global** grammar/macro/elaborator rules in `Monoidal`.
- **Axioms & Computability (`Tests/Audit/Axioms.lean`):** `Lean.collectAxioms` + `Lean.isNoncomputable` across every `Monoidal.*` declaration — strictly **0 forbidden axioms** (`sorryAx`, `Lean.ofReduceBool`) and **0 `noncomputable`** definitions.
- **Batteries Lint (`Tests/Audit/Lint.lean`):** Runs 7 Batteries linters (`unusedArguments`, `dupNamespace`, `defLemma`, `unusedTactic`, `unreachableTactic`, `docBlame`, `simpNF`) across `Monoidal` at compile time under `-DwarningAsError=true`.

### Layer 2: Computable Concrete Oracles (`Tests/Compute/`)
- Executes concrete algebra, coherence normalization (`TypeCart` pentagon/Kelly/`coherenceIso`), 125 `BraidedZMod` Yang–Baxter checks, `Simplex` + `universalMonoid` + `MonoidCat` round-trips, `Mat2Op` reversal, `NatTransEnd` bijection, and `Fubini` swap natively at runtime.

### Layer 3a: `Plausible` Atomic `Laws` & Property Suites (`Tests/Laws/`, `Tests/Properties/MonoidalProps.lean`)
- Executes flat, non-inheriting atomic `Laws` packets (`associativeLaws`, `leftUnitalLaws`, `rightUnitalLaws`) on `Mat2Obj` plus randomized `Plausible` property suites over `ZMod5`, `Mat2`, `Word`, `BraidedObj`, and `OrdMap3`.

### Layer 3b: `Plausible` Active Counterexample Falsification (`Tests/Properties/Falsification.lean`)
- Actively refutes 5 false strengthenings via `assertFalsified`, proving the randomized generator and property harness are sharp and non-vacuous.

### Layer 4: Micro-Tactics, Independence Models, Diamonds & API
- `Tests/Tactics/MicroTactics.lean`: Positive tests, 4 `#guard_msgs` diagnostic checks (`PMA-CAT-001..004`), `deriving HomExt`, and compiled kernel `Expr` proof-term inspection.
- `Tests/Models/Independence.lean`: 7 formal separating counter-models on isolated wrapper types (zero raw `Unit`/`Nat`/`Bool` collisions).
- `Tests/Diamonds.lean`: 7 real definitional equality (`rfl`) diamond probes under `set_option maxHeartbeats 20000`.
- `Tests/API/MonoidalAPI.lean`: Public API surface verification across Tiers I–VI.
- [`docs/LAW_TESTING_GENEALOGY.md`](LAW_TESTING_GENEALOGY.md) — Architectural decision record on QuickCheck, `checkers`, `Discipline`, and `quickcheck-classes`.
