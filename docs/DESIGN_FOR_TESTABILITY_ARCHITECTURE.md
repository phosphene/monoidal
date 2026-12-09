# Design-for-Testability (DfT) Architecture: `phosphene/monoidal`

This document records the empirical rationale, architectural invariants, and 5-layer native verification design behind the Phosphene Design-for-Testability (DfT) refactor of `phosphene/monoidal`.

---

## 1. Empirical Reasons for Refactoring

An audit of the initial `phosphene/monoidal` codebase identified eight concrete architectural and mathematical defects:

1. **Non-Autonomous Ground & Global Typeclass Collisions:** `Preorder` defined a global `Quiver P` for every `[LE P]`, and `Simplicial` defined a global `Quiver Nat`. Importing both polluted every `Nat`-indexed theorem and prevented independent testing of ground algebra.
2. **Global Pratt Parser Pollution:** All 11 categorical notations (`⟶`, `𝟙`, `≫`, `≅`, `⥤`, `⋙`, `⟹`, `⊟`, `⊛`, `≅_nat`, `ᵒᵖ`) were registered globally, adding parser-table overhead across unrelated modules.
3. **Unproven Mathematical Stubs & Redundant Axioms:**
   - `Kelly.lean` proved $\lambda_I = \rho_I$ only via an ad-hoc `strict` special case rather than Kelly's 1964 general monoidal theorem.
   - `SymmetricMonoidalCategory` redundantly postulated `unit_braiding` even though `braiding_right_unitor` and `braiding_left_unitor` hold in every `BraidedMonoidalCategory`.
   - `BinaryWords` reduced coherence to a thin groupoid (`WordHom.subsingleton`) instead of proving Mac Lane's syntactic coherence theorem (`evalPath b p₁ = evalPath b p₂`) in an arbitrary `MonoidalCategory`.
   - `Limit/Fubini.lean` lacked the actual categorical Fubini isomorphism $\int_p \int_c S \cong \int_{(p,c)} S$.
   - `Simplicial` omitted 3 of the 5 cosimplicial identities and left `universalMonoid` uninstantiated as a `MonoidIn`.
4. **No Genuine Separating Models:** There were no non-strict Cartesian models, no non-symmetric braided monoidal categories, and no non-commutative categories to witness opposite reversal (`Op`).
5. **No Runtime Testing Execution:** `Tests/Main.lean` bound `let _cfg ← loadConfig` without ever executing `Plausible`, `Tests.lean` had broken imports, and `Tests/Diamonds.lean` asserted the tautology `F.map (𝟙 X) = F.map (𝟙 X)`.
6. **Heavy Unused Dependencies:** `aesop` was pulled into the project without being used, while `Batteries` linters were never run.
7. **Misused Coercion (`CoeSort (MonoidIn B) B`):** Coercing an internal monoid to an object term via `CoeSort` (intended for types) broke idiomatic Lean sort coercion.
8. **Out-of-Band Shell Verification:** `README.md` referenced missing scripts (`audit-axioms.sh`), wrong workflow paths (`build.yml`), and a swapped Triangle equation in `docs/TESTING_DFT.md`.

---

## 2. Six-Tier Dependency-Acyclic Architecture

Every `.lean` file under `Monoidal/` is capped at **≤ 90 lines**, compiled with `-DwarningAsError=true`, **100% computable** (`0 noncomputable`), and strictly **zero external dependencies** (no Mathlib, Batteries, Plausible, or Aesop in `Monoidal/`).

```text
Tier I   : Monoidal.Ground          (0 category imports: Order, Word, Ordinal, Algebra)
             │
Tier II  : Monoidal.Primitive..Opposite  (Quiver..Category, IsoCancel, Functor, NatTrans, Product, Opposite)
             │
Tier III : Monoidal.Coherence       (Tensor, Associator, Unitors, Pentagon, Triangle, Kelly, Braiding, Symmetric, BinaryWords)
             │
Tier IV  : Monoidal.InternalMonoid, Action, Limit  (MonoidIn, LeftAction/RightAction, Wedges, Ends/Coends, Fubini)
             │
Tier V   : Monoidal.Return          (Thin, PreorderCat, Simplex, UniversalMonoid, MonoidCat, WordCat, NatTransEnd)
             │
Tier VI  : Monoidal.Model           (TypeCart, BraidedZMod, Mat2)
Meta/Tac : Monoidal.Meta, Tactics   (Compact SimpleScopedEnvExtension, deriving HomExt, scoped micro-tactics)
```

### Key Software Engineering Patterns

1. **Unbundled Ground, Bundled Categorical Objects (`CoeSort`):**
   - Tier I (`Monoidal/Ground/`) keeps algebra unbundled (`Preorder`, `OrderedMonoid`, `AlgMonoid`, `OrdMap`, `Word`, `ZMod5`, `Mat2`) for fast arithmetic and zero-overhead kernel computation.
   - Tiers V–VI (`Return/` and `Model/`) bundle carrier + structure into single-parameter structures (`TypeObj`, `MonoidCat`, `PreorderCat`) equipped with `CoeSort`, while thin/simplicial/word categories use collision-free explicit wrappers (`Thin P`, `Simplex`, `WordObj`).
2. **100% Lexical Modularity (`scoped` / `local`):**
   - Every notation, syntax rule, macro, and tactic in `Monoidal/` is `scoped` inside its domain namespace (`open scoped Monoidal.Primitive`, `open scoped Monoidal.Coherence`, `open scoped Monoidal.Tactics.Category`, etc.).
   - Enforced directly against Lean's compiled parser, macro, term-elab, and tactic-elab tables by `Tests/Audit/Syntax.lean`.
3. **Decomposed Semantic Metaprogramming (`Monoidal/Meta/`):**
   - `Monoidal/Meta/Registry.lean`: compact `SimpleScopedEnvExtension` storing `(Name × NormDomain)` keys (never heavy `Expr` graphs).
   - `Monoidal/Meta/DeriveExt.lean`: opt-in `registerDerivingHandler` (`deriving HomExt`) synthesizing `<Struct>.ext` with implicit parameters, running `instantiateMVars` + `Meta.check` prior to `addDecl`.
4. **Domain-Scoped Micro-Tactics (`Monoidal/Tactics/`):**
   - Imports only `Lean.Elab.Tactic.Basic` (zero monolithic search engines).
   - Provides `cat_assoc`, `iso_cancel_left`, `iso_cancel_right` (with structured `PMA-CAT-001..004` diagnostics), `tensor_norm`, and `ord_map_ext`.

---

## 3. The 5-Layer Native `lake test` Verification Suite

All verification executes natively via `lake build Monoidal Tests && lake test` (zero `grep` heuristics, zero shell-script gates):

| Layer | Modules | What Is Verified |
| :--- | :--- | :--- |
| **Layer 1: Static & Kernel Audits** | `Tests/Audit/{Hygiene,ModuleGraph,Syntax,Axioms,Lint}.lean` | UTF-8 & control bytes, `≤ 90`-line cap across all 120 `Monoidal/` files, Tier I–VI DAG isolation, zero external deps in `Monoidal`, zero unscoped global syntax/macros/tactics, `collectAxioms` (`0` forbidden axioms, `0 noncomputable`), and 7 Batteries `#lint-` checks. |
| **Layer 2: Computable Oracles** | `Tests/Compute/{Ground,Coherence,Simplicial,Limit}Compute.lean` | Exhaustive `ZMod5` & cosimplicial identities, non-commutative `Mat2`, `Word` normalization, non-strict `TypeCart` pentagon/Kelly/`coherenceIso` evaluation, 125 `BraidedZMod` Yang–Baxter checks, `Simplex` + `universalMonoid` + `MonoidCat` round-trips, `Mat2Op` reversal, `NatTransEnd` bijection, and `Fubini` swap. |
| **Layer 3a: Plausible Laws & Properties** | `Tests/Laws/*`, `Tests/Properties/{Harness,Generators,MonoidalProps}.lean` | Flat, non-inheriting atomic `Laws` bundles (`associativeLaws`, `leftUnitalLaws`, `rightUnitalLaws`) executed on `Mat2Obj`, plus randomized `Plausible` properties over `ZMod5`, `Mat2`, `Word`, `BraidedObj`, and `OrdMap3`. |
| **Layer 3b: Active Falsification** | `Tests/Properties/Falsification.lean` | `assertFalsified` actively refutes 5 false strengthenings (subtraction associativity, `Mat2` commutativity, `BraidedZMod` symmetry, arbitrary `Fin 3` monotonicity, naive `Word.rank` additivity). |
| **Layer 4: Kernel Meta, Models & Diamonds** | `Tests/Tactics/MicroTactics.lean`, `Tests/Models/Independence.lean`, `Tests/Diamonds.lean`, `Tests/API/MonoidalAPI.lean` | Positive tactic + `deriving HomExt` tests, 4 `#guard_msgs` diagnostic checks, kernel `Expr` proof-term inspection (`Iso.cancel_left` head & `SampleHom.ext`), 7 formal separating counter-models, 7 real `rfl` diamonds under `maxHeartbeats 20000`, and Tier I–VI API surface checks. |
