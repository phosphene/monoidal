# PHOSPHENE ATOMIC `Laws` & DFT ARCHITECTURE: `phosphene/monoidal`

A clean, self-sufficient architectural specification for Design for Testability
(DFT), Discrete Form Theory (DFT) quality gates, and atomic property-based law
verification in `phosphene/monoidal` (Lean 4.36.0, Lake 5.0.0; pure Lean kernel
in `Monoidal/`, with `Batteries` and `Plausible` strictly isolated to `Tests/` —
zero Mathlib, zero Aesop, zero shell wrapper scripts).

================================================================================

## 1. ARCHITECTURAL GENEALOGY & THE LEAN 4 PARADIGM SHIFT

================================================================================

Modern algebraic property-based testing evolved across four paradigms before
converging on Dependent Type Theory (DTT) in Lean 4:

```text
2000: QuickCheck (Claessen & Hughes, ICFP 2000)
      | Orthogonal triad: Arbitrary (Gen) + Shrinkable + Property
      v
2008: Checkers (Conal Elliott)
      | TestBatch = (String, [(String, Property)])
      | EqProp (observational / extensional equality under testing)
      | Flat, orthogonal law batches — zero shadow hierarchy engine
      |
      +----------------------------------------+
      |                                        |
2012: Scala Discipline (Hupel / Typelevel)     2018: quickcheck-classes (Andrew Martin)
      | RuleSet with bases : Seq[RuleSet]      | Rejected the reified shadow DAG
      | RuleSet.flatten with `seen` strings    | Laws = { typeclass, properties }
      | Workaround for Scala 2 erased traits   | Compiler typeclasses = Single Source
      |                                        |
      +----------------------------------------+--------------------------------+
                                                                                |
2026: Phosphene / Monoidal (Lean 4 Dependent Type Theory) <---------------------+
      - Kernel proofs (Tiers 1, 4, 5) certify universal truth (zero sorryAx).
      - Atomic `Laws` packets (Tiers 2, 3) verify the computational boundary:
        decidable/observational equality (`EqProp`), compiled C runtime (`test-runner`),
        and differential coherence oracles (`BinaryWords` -> `Delta` / `Preorder`).
```

### Why Lean 4 Rejects Reified `RuleSet` Shadow DAGs

In Scala 2, runtime reflection over trait hierarchies was erased and JUnit
required flat linear test queues, forcing `Discipline` to reify a dynamic
shadow copy of the algebraic inheritance graph (`bases : List RuleSet`) and
traverse it with string-based deduplication (`RuleSet.flatten`).

In `phosphene/monoidal`, reifying a shadow DAG inside `Tests/` is an
**architectural anti-pattern**:

1. **Single Source of Truth:** Lean 4's typeclass hierarchy (`Quiver` ->
   `HasComp` -> `IsAssociative`, `IsLeftUnital`, `IsRightUnital` -> `IsUnital`
   -> `Category`) is already a kernel-verified, cycle-free DAG. Duplicating that
   graph in test data structures couples test infrastructure to every mixin
   refactoring.
2. **Epistemic Division of Labor:** Unlike Scala or Haskell, Lean 4 proves
   associativity, unitality, Godement interchange, pentagon, and triangle
   coherence **universally in the kernel**. Runtime sampling via `Plausible`
   exists to test the **computational boundary**—verifying that `EqProp` / `BEq`
   realizations agree with propositional equality (`=`), that compiled C
   binaries execute without stack/memory faults on deep ASTs, and that
   differential evaluation oracles converge.

================================================================================

## 2. GROUNDING PRINCIPLES & ARCHITECTURAL INVARIANTS

================================================================================

1. **Fine-Grained Orthogonality (Atomic Decomposition):**
   Every operational and equational concept is isolated into its smallest unit
   of reason so intermediate strata (`Magmoidal`, `Semicategory`, `Unital`,
   `Prefunctor`, `Semifunctor`) can be proven and tested independently:

```text
       [Quiver Obj] (X ⟶ Y)
       /          \
  [HasId Obj]   [HasComp Obj] (f ≫ g)
       |              |
       |       [IsAssociative] ((f ≫ g) ≫ h = f ≫ (g ≫ h))
       |              |
       |       [Semicategory]
        \            /
   [IsLeftUnital] [IsRightUnital]
        \            /
          [IsUnital]
              |
          [Category]
```

2. **Mac Lane Literature Fidelity (CWM 1971, Chapter VII):**
   - **Diagrammatic Composition:** Arrows compose left-to-right (`f ≫ g : X ⟶ Z`
     for `f : X ⟶ Y` and `g : Y ⟶ Z`).
   - **Associator Orientation (CWM VII.1, p. 162):**
     `α_{A,B,C} : A ⊗ (B ⊗ C) ≅ (A ⊗ B) ⊗ C`.
   - **Pentagon (VII.1.5) & Triangle (VII.1.7) Coherence:**
     - Pentagon:
       `(𝟙 A ⊗ α_{B, C, D}) ≫ α_{A, B ⊗ C, D} ≫ (α_{A, B, C} ⊗ 𝟙 D) = α_{A, B, C ⊗ D} ≫ α_{A ⊗ B, C, D}`.
     - Triangle:
       `α_{A, I, C} ≫ (ρ_A ⊗ 𝟙 C) = 𝟙 A ⊗ λ_C`.
   - **Kelly Redundancy (1964):** `λ_e = ρ_e` is derived formally from
     Pentagon and Triangle rather than postulated as an axiom.

3. **Zero Hardcoded Fixtures (Total Procedural Generation):**
   No test suite may rely on hand-hardcoded concrete morphisms, fixed witness
   arrays, or brittle golden snapshot files. Every entity under test—objects,
   dependent morphisms (`X ⟶ Y`), `ZMod5` scalars, `Mat2` matrices, `BraidedObj`
   degrees, monotone ordinal maps (`OrdMap`), and binary word trees (`Word`)—is
   procedurally synthesized and shrunk via `Plausible.Arbitrary` and
   `Plausible.Shrinkable` while preserving dependent endpoint types.

4. **Formal Model Independence Over Imperative Mutation:**
   Because all core theorems are machine-checked by the Lean 4 kernel,
   imperative source-code mutation testing is rejected. Algebraic independence
   and non-vacuity of decomposed typeclasses are established by **formal
   separating counter-models** proved directly in kernel logic.

5. **Native Lake 5.0 Orchestration (Zero External Shell Scripts):**
   All build targets, compiler warning-as-error flags, UTF-8 / stub hygiene
   audits, property suites, and kernel axiom inspections are implemented
   natively in typed Lean 4 and orchestrated directly by `lake build` and
   `lake test` (`@[test_driver]`). No bash/shell wrapper scripts are permitted
   in the verification pipeline.

================================================================================

## 3. THE 5-TIER VERIFICATION PYRAMID & NATIVE LAKE 5.0 GATES

================================================================================

All commits to `main` are verified natively by `lake build` and `lake test`
across four typed DFT Gates and five verification tiers:

```text
               /\
              /  \
             /    \   TIER 5: KERNEL ENVIRONMENT & AXIOM AUDIT
            /------\  - Gate 4: importModules + CollectAxioms
           /        \ - Zero sorryAx, zero Lean.ofReduceBool
          /----------\  TIER 4: SYNTACTIC COHERENCE & DEFEQ DIAMONDS
         /            \ - BinaryWords rank metric ρ(w), p1 = p2
        /              \ - rfl + maxHeartbeats diamond verification
       /----------------\  TIER 3: ATOMIC `Laws` PACKETS (`test-runner`)
      /                  \ - Gate 3: lake test (@[test_driver])
     /                    \ - Non-inheriting delta law bundles + EqProp
    /----------------------\  TIER 2: PROCEDURAL PROPERTY FALSIFICATION
   /                        \ - Dependent Arbitrary / Shrinkable
  /                          \ - Differential oracles (Δ / Preorder)
 /----------------------------\  TIER 1: ATOMIC KERNEL PROOFS & `#guard`
/                              \ - Gate 2: lake build (-DwarningAsError)
/________________________________\ - Formal separating counter-models
```

### The Five Native Lake 5.0 Verification Layers (`lake build Monoidal Tests && lake test`)

| Layer | Native Lean / Lake Mechanism | Verification Scope | Hard Failure Condition |
| :--- | :--- | :--- | :--- |
| **Layer 1a** | `Tests/Audit/Hygiene.lean` (`String.fromUTF8?`) | All `.lean` files (`Monoidal` + `Tests`) | Malformed UTF-8 bytes, stray control chars, or any `Monoidal/` file exceeding `90` lines. |
| **Layer 1b** | `Tests/Audit/ModuleGraph.lean` | Compiled `.olean` import graph | Any Tier I `Ground` category import, tier DAG inversion, or external dep in `Monoidal`. |
| **Layer 1c** | `Tests/Audit/Syntax.lean` | Compiled parser/macro/elab tables | Any unscoped global syntax, notation, macro, term-elab, or tactic-elab rule in `Monoidal`. |
| **Layer 1d** | `Tests/Audit/Axioms.lean` (`collectAxioms` + `isNoncomputable`) | Full compiled `Monoidal` `.olean` env | Any `sorryAx`, `Lean.ofReduceBool` (`native_decide`), or `noncomputable` declaration. |
| **Layer 1e** | `Tests/Audit/Lint.lean` (`#lint-`) | All `Monoidal` declarations | Any failure across 7 Batteries linters under `-DwarningAsError=true`. |
| **Layer 2** | `Tests/Compute/*Compute.lean` | Concrete algebra, coherence, Δ, Fubini | Any runtime oracle mismatch across `Ground`, `TypeCart`, `BraidedZMod`, `Simplex`, `Mat2Op`, `NatTransEnd`, or `Fubini`. |
| **Layer 3a** | `Tests/Laws/*`, `Tests/Properties/MonoidalProps.lean` | Atomic `Laws` + `Plausible` properties | Any `Plausible` counterexample or `gaveUp` across `Mat2Obj`, `ZMod5`, `Mat2`, `Word`, `BraidedObj`, `OrdMap3`. |
| **Layer 3b** | `Tests/Properties/Falsification.lean` | 5 false strengthenings (`assertFalsified`) | Failure to actively refute a false algebraic claim with a counterexample. |
| **Layer 4** | `Tests/{Tactics,Models,Diamonds,API}/*` | Micro-tactics, models, diamonds, API | `#guard_msgs` mismatch, kernel `Expr` audit failure, heartbeat overflow (`> 20k`), or API drift. |

**Strict Kernel Soundness Rule (Zero `native_decide`):**
`native_decide` delegates proof obligations to the unverified C++ runtime and
injects `Lean.ofReduceBool` into the environment's axiom footprint. Every
computational proof in `phosphene/monoidal` must elaborate via kernel `decide`,
`rfl`, or explicit structural induction so its axiom set stays strictly within
`{propext, Classical.choice, Quot.sound}`.

================================================================================

## 4. ATOMIC `Laws` & TYPE-INDEXED `EqProp` ARCHITECTURE

================================================================================

### A. Type-Indexed Observational Equivalence (`EqProp`)

Following Conal Elliott (`checkers`, 2008) generalized to Dependent Type Theory,
morphisms `f, g : X ⟶ Y` in categories such as `Simplicial`, `NatTrans`, or
function spaces cannot always be compared via structural `BEq` (`==`). Instead,
atomic law packets parameterize over a type-indexed observational equality
class `EqProp`:

```lean
/-- Observational / extensional equivalence for runtime property testing.
    Defaults to `BEq` when decidable structural equality exists, or tests
    extensional agreement across sampled domain points for higher-order arrows. -/
class EqProp (α : Type u) where
  eqProp : α → α → Plausible.Gen Bool

instance [BEq α] : EqProp α where
  eqProp a b := pure (a == b)
```

For natural transformations `τ, σ : F ⟹ G`, `EqProp (F ⟹ G)` samples random
objects `X : C` via `[Arbitrary C]` and checks
`EqProp.eqProp (τ.app X) (σ.app X)`—turning extensional 2-categorical equality
into an executable, zero-boilerplate oracle.

### B. Flat, Non-Inheriting `Laws` Packets (`Tests/Laws/Core.lean`)

Following Andrew Martin (`quickcheck-classes`, 2018), each `Laws` record is a
**flat, non-inheriting bundle** testing strictly the equational delta
introduced by a single typeclass stratum:

* `associativeLaws` tests *only* `(f ≫ g) ≫ h ≃ f ≫ (g ≫ h)`.
* `leftUnitalLaws` tests *only* `𝟙 X ≫ f ≃ f`.
* `rightUnitalLaws` tests *only* `f ≫ 𝟙 Y ≃ f`.
* `naturalityLaws` tests *only* `F.map f ≫ τ.app Y ≃ τ.app X ≫ G.map f`.
* `godementInterchangeLaws` tests *only*
  `(α₁ ◫ β₁) ⊟ (α₂ ◫ β₂) ≃ (α₁ ⊟ α₂) ◫ (β₁ ⊟ β₂)`.
* `pentagonLaws` & `triangleLaws` test *only* Mac Lane VII.1.5 and VII.1.7.

There is **zero `bases` list**, **zero recursive flattening**, **zero `seen`
string deduplication**, and **zero duplicate execution**.

### C. Dependent-Type Preserving `Arbitrary` & `Shrinkable`

In Lean 4, morphisms `X ⟶ Y` are **dependent types** indexed by object
values `X Y : Obj`. When `Plausible` tests or shrinks a composable chain
`f : W ⟶ X`, `g : X ⟶ Y`, `h : Y ⟶ Z`:

1. Endpoints `W X Y Z : Obj` are sampled first via `[Arbitrary Obj]`.
2. Arrows are sampled per endpoint pair via `[∀ X Y : Obj, Arbitrary (X ⟶ Y)]`.
3. `Shrinkable (X ⟶ Y)` shrinks an arrow `g` to `g'` **at fixed endpoints
   `X` and `Y`**, guaranteeing that `f ≫ g' ≫ h` remains kernel-well-typed at
   every shrinking step.

### D. Deterministic Replay & Minimal Counterexamples

* `test-runner` reads an optional `LEAN_TEST_SEED` environment variable into
  `Plausible.Configuration` (`{ numInst := 100, maxSize := 50, randomSeed := seed }`).
* Unset `LEAN_TEST_SEED` draws system entropy and prints the active seed upon
  failure; setting `LEAN_TEST_SEED=<N>` deterministically replays the exact
  generator stream.
* Because every domain type implements `Shrinkable` and `Repr`, failure diagnostics
  emit the **minimal structural counterexample** directly.

================================================================================

## 5. MODULE-BY-MODULE DESIGN FOR TESTABILITY MAP

================================================================================

```text
Monoidal/
├── Ground/         [Tier I] Autonomous ground (0 category imports): Order, Word, Ordinal, Algebra
├── Primitive/      [Tier II] Quiver, HasId, HasComp, IsAssociative, IsUnital, Semicategory
├── Morphism/       [Tier II] Iso, IsoCancel, Mono, Epi
├── Functor/        [Tier II] PrefunctorObj → Prefunctor → Semifunctor → Functor
├── NatTrans/       [Tier II] Components → Naturality → Vertical/Horizontal → Godement
├── Product/        [Tier II] C × D, Bifunctor B × C ⥤ D, Mac Lane factorization
├── Opposite/       [Tier II] Cᵒᵖ, involutive opHom / unopHom
├── Coherence/      [Tier III] Tensor, Associator, Unitors, Pentagon, Triangle, Kelly, Braiding, Symmetric
│   └── BinaryWords/ [Tier III] WordPath, appendIso, mac_lane_coherence, toLeftNormal, coherenceIso
├── InternalMonoid/ [Tier IV] MonoidIn B ⟨M, μ, η⟩, MonoidHom, Mon_B, forgetful functor
├── Action/         [Tier IV] LeftAction M, RightAction M, cLact, regular reps
├── Limit/          [Tier IV] Filtered, Dinatural, Wedge, End, Coend, ParamEnd, Fubini
├── Return/         [Tier V] Thin, PreorderCat, Simplex, UniversalMonoid, MonoidCat, WordCat, NatTransEnd
├── Model/          [Tier VI] TypeCart (TypeObj), BraidedZMod (BraidedObj), Mat2 (Mat2Obj)
├── Meta/           [Meta] Compact SimpleScopedEnvExtension registry & `deriving HomExt`
└── Tactics/        [Meta] Scoped micro-tactics: cat_assoc, iso_cancel_left/right, tensor_norm, ord_map_ext

Tests/
├── Audit/
│   ├── Hygiene.lean      [Layer 1a] UTF-8, control chars, ≤ 90-line cap on Monoidal/
│   ├── ModuleGraph.lean  [Layer 1b] Tier I Ground isolation, DAG & dependency purity
│   ├── Syntax.lean       [Layer 1c] Zero unscoped global parser/macro/elab rules
│   ├── Axioms.lean       [Layer 1d] collectAxioms + isNoncomputable kernel audit
│   └── Lint.lean         [Layer 1e] 7 Batteries #lint- checks at compile time
├── Compute/
│   ├── GroundCompute.lean      [Layer 2] ZMod5, Mat2, Word, 40 cosimplicial checks
│   ├── CoherenceCompute.lean   [Layer 2] TypeCart pentagon/Kelly/coherenceIso & 125 Yang-Baxter checks
│   ├── SimplicialCompute.lean  [Layer 2] 27 Simplex checks, universalMonoid, MonoidCat round-trip
│   └── LimitCompute.lean       [Layer 2] Mat2Op reversal, NatTransEnd bijection, Fubini swap
├── Laws/
│   ├── Core.lean         [Layer 3a] EqProp, PropertyTest, flat Laws record, lawsCheck
│   └── Primitive.lean    [Layer 3a] associativeLaws, leftUnitalLaws, rightUnitalLaws
├── Properties/
│   ├── Harness.lean        [Layer 3a/b] assertPlausible & assertFalsified runners
│   ├── Generators.lean     [Layer 3a/b] Arbitrary / Shrinkable for ZMod5, Mat2, Mat2Obj, BraidedObj, Word, OrdMap3
│   ├── MonoidalProps.lean  [Layer 3a] Atomic Laws on Mat2Obj + 9 randomized Plausible suites
│   └── Falsification.lean  [Layer 3b] 5 active Plausible counterexample falsifications
├── Tactics/
│   └── MicroTactics.lean [Layer 4] Positive tactic & deriving HomExt tests, #guard_msgs, kernel Expr audit
├── Models/
│   └── Independence.lean [Layer 4] 7 formal separating counter-models on isolated wrappers
├── API/
│   └── MonoidalAPI.lean  [Layer 4] Compile-time Tier I–VI public API surface checks
├── Diamonds.lean         [Layer 4] 7 real rfl diamond probes under maxHeartbeats 20000
└── Main.lean             [Driver] @[test_driver] `test-runner` executing all 5 layers natively
```

### Self-Sufficient Domain Models & Procedural Oracles

1. **Autonomous Ordinal Ground & Simplicial Category `Δ` (`Monoidal.Ground.Ordinal`, `Monoidal.Return.SimplexCat`):**
   - **Ground (`OrdMap m n`):** Zero category imports, computable `DecidableEq`/`BEq`, coface (`delta`) and codegeneracy (`sigma`) operators, **all 5 cosimplicial identities** (`delta_comp_delta`, `sigma_comp_sigma`, `delta_sigma_lt`, `delta_sigma_same`, `delta_sigma_succ`, `delta_sigma_gt`), and ordinal addition `addMap`.
   - **Return (`Simplex` & `universalMonoid`):** Collision-free wrapper `Simplex` (zero global `Quiver Nat`) equipped with a full `MonoidalCategory Simplex` instance and the genuine `universalMonoid : MonoidIn Simplex` (`μ = σ_0`, `η = δ_0`).
   - **Procedural Generator:** `Arbitrary OrdMap3` synthesizes valid weakly monotone maps in `OrdMap 3 3`, while `Falsification.lean` actively refutes monotonicity of arbitrary `Fin 3` triples.

2. **Non-Commutative Matrices & Opposite Reversal (`Monoidal.Model.Mat2`):**
   - `Mat2Obj` carries associative, unital, non-commutative `2×2` matrices over `ZMod5`.
   - Exercises atomic `Laws` (`associativeLaws`, `leftUnitalLaws`, `rightUnitalLaws`) at runtime, witnesses `op_reverses_comp`, and is actively falsified against commutativity.

3. **Non-Strict Cartesian & Non-Symmetric Braided Models (`Monoidal.Model.TypeCart`, `BraidedZMod`):**
   - `TypeObj` (bundled with `CoeSort`) provides a non-strict Cartesian `SymmetricMonoidalCategory` where `α`, `λ`, `ρ`, `γ` are genuinely non-identity, serving as the semantic target for `evalPath`, `coherenceIso`, and Kelly's theorems.
   - `BraidedObj` carries `ℤ/5ℤ` braiding phases `2^{ab} mod 5`, satisfying both hexagons and `yang_baxter` while refuting symmetry (`braiding_not_symmetric` in kernel + active Plausible falsification).

4. **Preorders & Thin Categories (`Monoidal.Ground.Order`, `Monoidal.Return.ThinCat`):**
   - Tier I keeps `Preorder` and `OrderedMonoid` unbundled; Tier V wraps them into collision-free `Thin P` (`Category` & `MonoidalCategory`) and `CoeSort`-bundled `PreorderCat`.

================================================================================

## 6. ARCHITECTURAL PATTERNS vs. ANTI-PATTERNS

================================================================================

### 1. Native Lake 5.0 `@[test_driver]` vs. Out-of-Band Shell Scripts (`verify.sh`)

* **[ANTI-PATTERN] Bash / Shell Verification Wrappers (`./scripts/verify.sh`):**
  Orchestrating build gates, `grep` regex checks, or `#print axioms` text
  scraping in shell scripts outside Lake's build graph. Shell scripts are
  platform-fragile, parse comments/strings erroneously, and decouple CI
  verification from `lake test`.
* **[PATTERN] Declarative `lakefile.lean` + Typed Lean 4 Gate Auditors:**
  Configure `-DwarningAsError=true` and `@[test_driver]` directly in
  `lakefile.lean`, and execute UTF-8 integrity checks (`String.fromUTF8?`) and
  `Lean.importModules` + `CollectAxioms` environment audits inside
  `test-runner` during `lake test`.

### 2. Atomic Non-Inheriting `Laws` vs. Reified Shadow DAGs (`RuleSet`)

* **[ANTI-PATTERN] Reifying a Shadow Inheritance Tree in Test Code:**
  Building recursive `RuleSet` trees (`bases : List RuleSet`) with string-based
  `seen` deduplication (`RuleSet.flatten`). This duplicates Lean 4's native
  typeclass DAG, violates Single Source of Truth, and obscures fault localization.
* **[PATTERN] Flat, Orthogonal `Laws` Packets (`quickcheck-classes` Style):**
  Each `Laws` packet tests strictly the equational delta of one typeclass
  stratum (`associativeLaws`, `leftUnitalLaws`, `rightUnitalLaws`,
  `naturalityLaws`, `godementInterchangeLaws`, `pentagonLaws`, `triangleLaws`),
  delegating hierarchy composition cleanly to Lean's typeclass system and the
  top-level `test-runner` sequence.

### 3. Type-Indexed `EqProp` & Procedural Generators vs. Hardcoded Fixtures

* **[ANTI-PATTERN] Hand-Hardcoded Morphisms, Golden Snapshots, or Raw `BEq`:**
  Testing only hand-picked arrows (e.g., `δ_0^2`), comparing output against
  external `.golden` files, or forcing higher-order morphisms (`NatTrans`) into
  structural `BEq`.
* **[PATTERN] Observational `EqProp` + Dependent `Arbitrary` / `Shrinkable`:**
  Use type-indexed `EqProp` for extensional morphism comparison and derive
  dependent `Arbitrary` / `Shrinkable` instances across `Product`, `Simplicial`,
  `Preorder`, and `BinaryWords` so every law executes over procedurally
  generated, endpoint-preserving distributions.

### 4. Formal Separating Counter-Models vs. Imperative Mutation Testing

* **[ANTI-PATTERN] Source Mutation Testing or Unverified Spec Orthogonality:**
  Running imperative source-mutators or assuming that decomposed mixins
  (`IsLeftUnital` vs. `IsRightUnital`, `HasComp` vs. `IsAssociative`) are
  genuinely independent without proof.
* **[PATTERN] Formal Separating Counter-Models in Kernel Logic:**
  Prove explicit negative theorems on minimal isolated wrapper structures inside
  `Tests/Models/Independence.lean` (7 counter-models covering associativity,
  left/right unitality, Pentagon, Triangle, symmetry, and filteredness). This
  formally certifies both non-vacuity and strict axiom minimality.

### 5. Definitional Equality (`rfl`) Diamonds vs. Propositional-Only Synthesis

* **[ANTI-PATTERN] Unchecked Typeclass Diamonds Across Decomposed Mixins:**
  Allowing `Product (C × D)` or `Functor.id` composition to synthesize two
  `HasComp` or `HasId` instances that agree only propositionally rather than
  definitionally, causing downstream dependent rewrites to fail or explode.
* **[PATTERN] Compile-Time `rfl` + `maxHeartbeats` Diamond Probes:**
  Verify every typeclass diamond in `Tests/Diamonds.lean` at Gate 2 (`lake build`)
  using `example : lhs = rhs := rfl` under a strict `set_option maxHeartbeats 20000`
  budget, proving kernel-identical term synthesis without unfolding blowup.

================================================================================

## 7. COMPLETE REFERENCE IMPLEMENTATIONS

================================================================================

### Reference 1: Declarative `lakefile.lean` Configuration (Zero Shell Wrappers)

```lean
import Lake
open Lake DSL

package «monoidal» where
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib «Monoidal»

lean_lib «Tests» where
  globs := #[.submodules `Tests]

@[test_driver]
lean_exe «test-runner» where
  root := `Tests.Main
  supportInterpreter := true
```

### Reference 2: Gate 1 Typed UTF-8 & Source Hygiene Auditor (`Tests/Audit/Hygiene.lean`)

```lean
namespace Phosphene.Audit

/-- Gate 1: Verifies valid UTF-8 encoding and absence of stray control bytes
    across all `.lean` files without external shell scripts. -/
def auditSourceTree (root : System.FilePath) : IO Unit := do
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      let bytes ← IO.FS.readBinFile entry
      match String.fromUTF8? bytes with
      | none =>
        throw <| IO.userError s!"[GATE 1 FAIL] Invalid UTF-8 sequence in {entry}"
      | some text =>
        for c in text.toList do
          if c.val < 32 && c != '\n' && c != '\r' && c != '\t' then
            throw <| IO.userError
              s!"[GATE 1 FAIL] Stray control character (0x{Nat.toDigits 16 c.val}) in {entry}"

end Phosphene.Audit
```

### Reference 3: Type-Indexed `EqProp` & Atomic `Laws` Engine (`Tests/Laws/Core.lean`)

```lean
import Plausible

namespace Phosphene.Testing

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

def checkProp {p : Prop} [Plausible.Testable p]
    (cfg : Plausible.Configuration) : IO Bool := do
  match ← Plausible.Testable.checkIO p cfg with
  | .success _ => return true
  | .gaveUp _  => return false
  | .failure _ => return false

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
```

### Reference 4: Orthogonal `Primitive` Law Packets (`Tests/Laws/Primitive.lean`)

```lean
import Plausible
import Monoidal.Primitive.Quiver
import Monoidal.Primitive.Identity
import Monoidal.Primitive.Composition
import Tests.Laws.Core

namespace Phosphene.Testing.Laws

open Plausible Phosphene.Testing

/-- Tests strictly `IsAssociative` delta; does not assume or test identities. -/
def associativeLaws (C : Type u) [Quiver C] [HasComp C]
    [Arbitrary C]
    [∀ X Y : C, Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsAssociative"
  properties := [
    ⟨"associative", fun cfg => checkProp (p := ∀ (W X Y Z : C)
        (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        (((f ≫ g) ≫ h) == (f ≫ (g ≫ h))) = true) cfg⟩
  ]

/-- Tests strictly `IsLeftUnital` delta. -/
def leftUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [Arbitrary C]
    [∀ X Y : C, Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsLeftUnital"
  properties := [
    ⟨"id_comp", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((𝟙 X ≫ f) == f) = true) cfg⟩
  ]

/-- Tests strictly `IsRightUnital` delta. -/
def rightUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [Arbitrary C]
    [∀ X Y : C, Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsRightUnital"
  properties := [
    ⟨"comp_id", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((f ≫ 𝟙 Y) == f) = true) cfg⟩
  ]

end Phosphene.Testing.Laws
```

### Reference 5: Unified 5-Layer `test-runner` (`Tests/Main.lean`)

See [`Tests/Main.lean`](../Tests/Main.lean) for the live implementation that executes:
1. **Layer 1:** `auditSourceTree "Monoidal" (maxLines := some 90)`, `auditSourceTree "Tests"`, `auditModuleGraph`, `auditScopedSyntax`, `auditMonoidalAxioms (enforceComputable := true)`, and compile-time `Tests.Audit.Lint` (`#lint-`).
2. **Layer 2:** `runGroundComputeOracles`, `runCoherenceComputeOracles`, `runSimplicialComputeOracles`, `runLimitComputeOracles`.
3. **Layer 3a:** `runPlausiblePropertySuites cfg` (executing `associativeLaws`, `leftUnitalLaws`, `rightUnitalLaws` on `Mat2Obj` + 9 randomized `Plausible` suites).
4. **Layer 3b:** `runFalsificationSuites` (actively refuting 5 false strengthenings via `assertFalsified`).
5. **Layer 4:** `verifyMicroTacticsKernelExpr` + compile-time `Independence`, `Diamonds`, and `MonoidalAPI`.
