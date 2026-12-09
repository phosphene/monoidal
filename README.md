# `phosphene/monoidal`

> Sovereign, first-principles formalization of monoidal category theory in Lean 4 (`4.36.0` / Lake `5.0.0`). Built from primary literature (Saunders Mac Lane, G. M. Kelly, Roger Godement, Samuel Eilenberg) under a strict 6-tier Phosphene Design-for-Testability (DfT) architecture and 5-layer native `lake test` verification suite. Zero Mathlib dependency; zero external dependencies in `Monoidal/`.

[![CI](https://github.com/phosphene/monoidal/actions/workflows/ci.yml/badge.svg)](https://github.com/phosphene/monoidal/actions/workflows/ci.yml)

---

## Core Architectural Invariants

1. **Six-Tier Dependency-Acyclic Architecture:**
   - **Tier I (`Monoidal/Ground/`):** Autonomous mathematical ground (`Order`, `Word`, `Ordinal`, `Algebra`) with **zero** category imports (kernel-enforced by `Tests/Audit/ModuleGraph.lean`).
   - **Tier II (`Monoidal/Primitive/` .. `Opposite/`):** Atomic categorical primitives (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsLeftUnital`, `IsRightUnital`, `IsUnital`, `Semicategory`, `Category`), `Iso` cancellation, functors, natural transformations + Godement interchange, products, and opposites.
   - **Tier III (`Monoidal/Coherence/`):** Full Mac Lane Chapter VII & XI coherence — Kelly's 1964 theorem in any `MonoidalCategory`, braided unitor & Yang–Baxter theorems in any `BraidedMonoidalCategory`, tightened `SymmetricMonoidalCategory`, and the syntactic Mac Lane Coherence Engine (`mac_lane_coherence`, `toLeftNormal`, `coherenceIso`).
   - **Tier IV (`Monoidal/InternalMonoid/`, `Action/`, `Limit/`):** Internal monoids, left/right actions & regular representations, filtered categories, dinatural transformations, wedges, ends/coends, and Mac Lane's Categorical Fubini Theorem (`iteratedEndIsoDoubleEnd`, `doubleEndSwapIso`).
   - **Tier V (`Monoidal/Return/`):** Meserve returnability bridges with collision-free wrappers and `CoeSort`-bundled objects (`Thin`, `PreorderCat`, `Simplex`, `universalMonoid`, `MonoidCat`, `WordObj`, `NatTransEnd`).
   - **Tier VI (`Monoidal/Model/`):** Concrete separating models — non-strict Cartesian `TypeObj`, non-symmetric `BraidedObj` (`ℤ/5ℤ` phase `2^{ab} mod 5`), and non-commutative `Mat2Obj`.
2. **100% `scoped` Lexical Modularity:** Every notation, syntax rule, macro, and tactic in `Monoidal/` is `scoped` inside its domain namespace (`open scoped Monoidal.Primitive`, `open scoped Monoidal.Coherence`, `open scoped Monoidal.Tactics.Category`, etc.) — verified directly against Lean's compiled parser and elaborator tables.
3. **Decomposed Metaprogramming & Domain Micro-Tactics (`Monoidal/Meta/`, `Monoidal/Tactics/`):**
   - Compact `SimpleScopedEnvExtension` registry and opt-in `deriving HomExt` (`registerDerivingHandler`).
   - Lightweight scoped micro-tactics (`cat_assoc`, `iso_cancel_left`, `iso_cancel_right`, `tensor_norm`, `ord_map_ext`) with zero `aesop` dependency.
4. **100% Computable Micro-Module Core:** Every `.lean` file in `Monoidal/` is **≤ 90 lines**, compiled with `-DwarningAsError=true`, **0 `noncomputable`** declarations, **0 forbidden axioms**, and **0 external dependencies** (`batteries` and `plausible` live strictly in `Tests/`).
5. **Mac Lane Literature Fidelity (CWM 1971):**
   - Diagrammatic composition ($f \gg g$).
   - Associator orientation: $\alpha_{A, B, C} : A \otimes (B \otimes C) \xrightarrow{\sim} (A \otimes B) \otimes C$.
   - Triangle orientation: $\alpha_{A, I, C} \gg (\rho_A \otimes \mathrm{id}_C) = \mathrm{id}_A \otimes \lambda_C$.

---

## Repository Structure

```text
Monoidal/
├── Ground/           -- Tier I: Autonomous ground (0 category imports)
│   ├── Order/        -- Preorder, OrderedMonoid
│   ├── Word/         -- Inductive Word, length, rank, leftNormalForm
│   ├── Ordinal/      -- OrdMap, delta/sigma, all 5 cosimplicial identities, addMap
│   └── Algebra/      -- AlgMonoid, ZMod5 (pow2_add), non-commutative Mat2
├── Primitive/        -- Tier II: Quiver, HasId, HasComp, IsAssociative, Unitality, Semicategory
├── Morphism/         -- Iso, IsoCancel, Mono, Epi
├── Functor/          -- PrefunctorObj → Prefunctor → Semifunctor → Functor
├── NatTrans/         -- Components, Naturality, Vertical, Horizontal, Godement Interchange, Iso
├── Product/          -- C × D, Bifunctor, Mac Lane factorization
├── Opposite/         -- Cᵒᵖ, involutive opHom/unopHom
├── Coherence/        -- Tier III: Tensor, Associator, Unitors, Pentagon, Triangle
│   ├── Kelly/        -- Kelly (1964) right/left unitor tensor & λ_I = ρ_I (general MonoidalCategory)
│   ├── Braiding/     -- BraidedMonoidalCategory, braiding unitors, Yang-Baxter, Symmetric
│   └── BinaryWords/  -- WordPath, appendIso, mac_lane_coherence, toLeftNormal, coherenceIso
├── InternalMonoid/   -- Tier IV: MonoidIn, MonoidHom, Mon_B, forgetful functor
├── Action/           -- LeftAction, RightAction, regular representations, cLact
├── Limit/            -- Filtered, Dinatural, Wedge, End, Coend, ParamEnd, Fubini
├── Return/           -- Tier V: Thin, PreorderCat, Simplex, UniversalMonoid, MonoidCat, WordCat, NatTransEnd
├── Model/            -- Tier VI: TypeCart (TypeObj), BraidedZMod (BraidedObj), Mat2 (Mat2Obj)
├── Meta/             -- Compact SimpleScopedEnvExtension registry & `deriving HomExt`
└── Tactics/          -- Scoped micro-tactics: cat_assoc, iso_cancel_left/right, tensor_norm, ord_map_ext

Tests/
├── Audit/            -- Layer 1: Hygiene (≤90 lines), ModuleGraph, Syntax, Axioms, Batteries Lint
├── Compute/          -- Layer 2: Ground, Coherence, Simplicial, and Limit computable oracles
├── Laws/             -- Layer 3a: Flat atomic Laws packets (associative, left/right unital)
├── Properties/       -- Layer 3a & 3b: Plausible generators, property suites, & 5 falsification suites
├── Tactics/          -- Layer 4: Micro-tactics, deriving HomExt, #guard_msgs, kernel Expr audit
├── Models/           -- Layer 4: 7 formal separating counter-models (Independence.lean)
├── API/              -- Layer 4: Tier I–VI public API surface checks
├── Diamonds.lean     -- Layer 4: 7 real defeq diamond probes under 20k heartbeats
└── Main.lean         -- Unified native `@[test_driver]` runner (`lake test`)
```

---

## Verifying Locally

Ensure Lean `4.36.0` and Lake `5.0.0` are in your `PATH`:

```bash
# Build the pure core library and full test suite (-DwarningAsError=true)
lake build Monoidal Tests

# Execute all 5 native verification layers (audits, compute oracles, Plausible laws & falsification)
lake test
```

Deterministic seed replay for `Plausible` property & falsification suites:

```bash
LEAN_TEST_SEED=20261209 lake test
```

---

## Documentation

- **[`docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md`](docs/DESIGN_FOR_TESTABILITY_ARCHITECTURE.md)** — Empirical reasons for refactoring, 6-tier architecture, lexical modularity, micro-generators, and 5-layer verification design.
- **[`docs/TESTING_DFT.md`](docs/TESTING_DFT.md)** — Atomic `Laws` specification, `EqProp`, procedural generators, and verification standards.
- **[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)** — Mathematical conventions, atomic categorical hierarchy, Godement 2-calculus, Mac Lane coherence, and Categorical Fubini.
- **[`docs/STANDARDS.md`](docs/STANDARDS.md)** — Operational invariants and native Lake 5.0 quality gates.
- **[`docs/LAW_TESTING_GENEALOGY.md`](docs/LAW_TESTING_GENEALOGY.md)** — Architectural decision record on QuickCheck, `checkers`, `Discipline`, and `quickcheck-classes`.

---

## Primary Literature References

- **Eilenberg, S., & Mac Lane, S.** (1945). *General Theory of Natural Equivalences*. Trans. AMS 58(2), 231–294.
- **Godement, R.** (1958). *Topologie algébrique et théorie des faisceaux*. Hermann, Paris.
- **Kelly, G. M.** (1964). *On the MacLane Conditions for Bicategories of Associativity*. J. Algebra 1(4), 397–402.
- **Mac Lane, S.** (1963). *Natural Associativity and Commutativity*. Rice Univ. Studies 49(4), 28–46.
- **Mac Lane, S.** (1971). *Categories for the Working Mathematician* (2nd ed. 1998). GTM Vol. 5, Springer-Verlag. (Chapters VII, IX, XI).
