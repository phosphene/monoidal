# Verification Standards & Discrete Form Theory (DFT)

All contributions and module developments in `phosphene/monoidal` are subject to strict, automated quality and soundness gates under the **5-Tier Verification Pyramid**.

Comprehensive design for testability, Scala `Discipline` `RuleSet` integration, and property generators are documented in [`docs/TESTING_DFT.md`](TESTING_DFT.md).

---

## The Four Phosphene DFT Gates

Every commit submitted to `main` must pass all four gates via `./scripts/verify.sh`:

### Gate 1: Source Hygiene & 7-Bit ASCII Compliance
- **Source Hygiene:** No unused identifiers, unreferenced source leaks, or orphan definitions.
- **No In-Band Stubs:** Absolutely zero `sorry` placeholders, `admit`, or unresolved tasks in source trees.
- **Character Encoding:** Files must adhere to standard 7-bit ASCII / UTF-8 compliance without corrupted binary artifacts or trailing control sequences.

### Gate 2: Compile-Time Verification (`lake build`)
- Covers **Tier 1** (atomic kernel proofs) and **Tier 4** (definitional equality diamond probes and `#guard` reflections).
- All Lean modules must compile cleanly with zero errors and zero heartbeat timeouts.
- Every module must carry compile-time reflection assertions (`#guard`) that check both static typing and computational reduction.
- Warnings are treated as build impediments and eliminated.

### Gate 3: Runtime Integration Suite (`lake test`)
- Covers **Tier 2** (procedural property falsification) and **Tier 3** (`Discipline` `RuleSet` test driver execution).
- The standalone test executable (`test-runner`) must execute all end-to-end integration tests without panic or assertion failure.
- Concrete instances (such as preorders, discrete spaces, additive monoidal categories, and finite ordinals) verify that abstract categorical typeclasses instantiate consistently on real data.

### Gate 4: Zero-Axiom Footprint Audit
- Covers **Tier 5** (axiom audit and kernel soundness).
- Every theorem exported by public module facades is audited using `#print axioms`.
- **Prohibited Axioms:**
  - `sorryAx` (Strictly forbidden: any occurrence fails CI).
  - `Lean.ofReduceBool` (Prohibited: `native_decide` dynamic computation escapes are rejected; only kernel `decide` or `rfl` permitted).
- Only standard Lean foundational axioms (such as `Quot.sound`, `propext`, `Classical.choice`) are permissible when required.

- **[`docs/LAW_TESTING_GENEALOGY.md`](LAW_TESTING_GENEALOGY.md)** — Architectural decision record tracing the 25-year genealogy of algebraic law testing (QuickCheck, Conal Elliott's `checkers`, Scala `Discipline`, and Haskell `quickcheck-classes`), detailing why atomic non-inheriting `Laws` packets supersede shadow DAG flattening.
