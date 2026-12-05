# Verification Standards & Discrete Form Theory (DFT)

All contributions and module developments in `phosphene/monoidal` are subject to strict, automated quality and soundness gates.

## The Four Phosphene DFT Gates

Every commit submitted to `main` must pass all four gates via `./scripts/verify.sh`:

### Gate 1: Source Hygiene & 7-Bit ASCII Compliance
- **No Unused Identifiers:** Codebases must remain lean and strictly typed.
- **No In-Band Stubs:** Absolutely zero `sorry` placeholders, `admit`, or unresolved tasks in source trees.
- **Character Encoding:** Files must adhere to standard UTF-8 / ASCII compliance without corrupted binary artifacts or trailing control sequences.

### Gate 2: Compile-Time Verification (`lake build`)
- All Lean modules must compile cleanly with zero errors.
- Every module must carry compile-time reflection assertions (`#guard`) that check both static typing and computational reduction.
- Warnings are treated as build impediments and eliminated.

### Gate 3: Runtime Integration Suite (`lake test`)
- The standalone test executable (`test-runner`) must execute all end-to-end integration tests without panic or assertion failure.
- Concrete instances (such as preorders, discrete spaces, additive monoidal categories, and finite ordinals) verify that abstract categorical typeclasses instantiate consistently on real data.

### Gate 4: Zero-Axiom Footprint Audit
- The core library enforces strict foundational soundness.
- Every theorem exported by public module facades is audited using `#print axioms`.
- **Prohibited Axioms:**
  - `sorryAx` (Strictly forbidden: any occurrence fails CI).
  - `Lean.ofReduceBool` (Prohibited: dynamic computation escapes are rejected).
- Only standard Lean foundational axioms (such as `Quot.sound`, `propext`, `Classical.choice`) are permissible when required.
