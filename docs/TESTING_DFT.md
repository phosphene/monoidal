# Lean 4 Testing Pyramid & Design for Testability (DFT): `phosphene/monoidal`

A pure 7-bit ASCII reference architecture for Design for Testability (DFT) and multi-tier verification in `phosphene/monoidal`—a modular, Mathlib-free Category Theory library built on Lean 4.36.0, Lake 5.0.0, Batteries, Aesop, and Plausible.

---

## 1. Conceptual Invariants & Architectural Design

1. **Atomic Separation of Operations from Laws:**
   - Operational typeclasses (`Quiver`, `HasId`, `HasComp`) define arrows, identities (`id`), and diagrammatic composition (`>>`) without postulating equations.
   - Property typeclasses (`IsAssociative`, `IsLeftUnital`, `IsRightUnital`, `IsUnital`) isolate individual axioms into smallest units of reason.
   - Intermediate algebraic strata (`Magmoidal`, `Semicategory`, `Unital`, `Prefunctor`, `Semifunctor`) are verified and tested independently before assuming full categories or monoidal coherence.

2. **Mac Lane Literature Fidelity (CWM 1971, Chapter VII):**
   - Associator direction follows Mac Lane (VII.1, p. 162):
     `alpha_{A,B,C} : A (x) (B (x) C) ~= (A (x) B) (x) C`.
   - All diagrams commute in diagrammatic order (`f >> g`).

3. **Zero-Mathlib Pure Kernel:**
   - Built strictly on `Lean 4.36.0 + Lake 5.0.0 + Batteries + Aesop + Plausible`.
   - Zero Mathlib dependency keeps elaboration fast, dependency graphs transparent, and axiom footprints minimal.

4. **Scala `Discipline` Law Harnesses & Zero Hardcoded Fixtures:**
   - Every decomposed algebraic law mixin has a corresponding polymorphic `RuleSet` harness (modeled on Scala `Discipline` / Typelevel `Cats-Laws`).
   - **Zero Hand-Hardcoded Test Instances or Fixtures:** All objects, dependent morphisms (`X ~> Y`), functors, natural transformations, `SimplicialHom` arrows, and `BinaryWords.Word` trees are procedurally synthesized and shrunk via `Plausible.Arbitrary` and `Plausible.Shrinkable`.
   - **Formal Model Independence Over Mutation:** Rather than imperative mutation testing, algebraic independence is proved via formal separating models (e.g., an instance of `HasComp` proving `Not (IsAssociative)`).

---

## 2. The 5-Tier Verification Pyramid & 4 Quality Gates

```text
               /\
              /  \
             /    \   TIER 5: AXIOM AUDIT & KERNEL SOUNDNESS
            /------\  - Gate 4: #print axioms audit
           /        \ - Zero sorryAx, zero Lean.ofReduceBool
          /----------\  TIER 4: SYNTACTIC COHERENCE & DEFEQ DIAMONDS
         /            \ - BinaryWords rank metric rho(w), p1 = p2
        /              \ - rfl + maxHeartbeats diamond checks
       /----------------\  TIER 3: DISCIPLINE RULESETS & LAKE TEST
      /                  \ - Gate 3: lake test (@[test_driver])
     /                    \ - Hierarchical RuleSet DAG execution
    /----------------------\  TIER 2: PROCEDURAL PROPERTY FALSIFICATION
   /                        \ - Arbitrary / Shrinkable generators
  /                          \ - Differential oracles (Delta/Preorder)
 /----------------------------\  TIER 1: ATOMIC PRIMITIVE KERNEL PROOFS
/                              \ - Gate 2: lake build (Quiver -> Kelly)
/________________________________\ - Formal separating counter-models
```

### The 4 Phosphene DFT Quality Gates

| Gate | Command / Check | Scope | Hard Failure Condition |
| :--- | :--- | :--- | :--- |
| **Gate 1** | Source Hygiene & ASCII Audit | All `.lean` files | Non-7-bit ASCII chars or unreferenced source leaks. |
| **Gate 2** | `lake build` (Tiers 1-5) | Kernel proofs & `rfl` | Any elaboration error, heartbeat timeout, or failed `#guard`. |
| **Gate 3** | `lake test` (Tier 3) | `@[test_driver]` suite | Non-zero exit code from `Discipline` `RuleSet` suites. |
| **Gate 4** | `#print axioms` Audit | All exported theorems | Presence of `sorryAx` or `Lean.ofReduceBool` (`native_decide`). |

*(CRITICAL KERNEL RULE: Never use `native_decide` for proofs. It introduces `Lean.ofReduceBool`, trusting the unverified C++ compiler/runtime rather than the Lean kernel. Use kernel `decide`, `rfl`, or explicit structural induction.)*

---

## 3. Scala `Discipline` Architecture in Lean 4 (`RuleSet`)

### A. Composable, Diamond-Safe Law Harnesses

In Scala `Discipline`, algebraic laws are organized as a DAG of `RuleSet`s that inherit parent laws without duplicating execution across diamond hierarchies (e.g., `Monoidal` inherits `Category` both directly and via `Bifunctor`).

```text
       SemicategoryRules (associative)
               ^
               |
        CategoryRules (left_unital, right_unital)
            ^     ^
            |     |
            |   BifunctorRules (map_id, map_comp)
            |     ^
            +----+---+
                 |
           MonoidalRules (pentagon, triangle)
```

- **Zero Boilerplate Per Categorical Construction:** Adding a new categorical construction (`Product C D`, `Simplicial`, `Preorder`, `MonoidIn B`, `LeftAction M`) requires only structural `Arbitrary` and `Shrinkable` instances—never hand-written test cases. One call to `MonoidalRules.monoidal` flattens the entire DAG, deduplicates shared ancestor `RuleSet`s, and checks every inherited property with hierarchical naming: `Monoidal.Category.Semicategory.associative`.

### B. Dependent-Type Preserving `Arbitrary` & `Shrinkable`

Unlike Scala `Cats` (where morphisms `F[A, B]` take two type parameters), Lean 4 morphisms `X ~> Y` are **dependent types** (`Obj -> Obj -> Type v`).
- **Compositional Generation:** Generate endpoints `X Y Z W : Obj` via `[Arbitrary Obj]`, then sample composable chains `f : X ~> Y`, `g : Y ~> Z`, `h : Z ~> W` via `[forall X Y : Obj, Arbitrary (X ~> Y)]`.
- **Type-Safe Dependent Shrinking:** `Shrinkable (Y ~> Z)` shrinks `g` to `g'` while keeping `Y` and `Z` fixed, guaranteeing that `f >> g' >> h` remains well-typed in the Lean kernel throughout counterexample minimization.

### C. Reproducible Execution via `Plausible.Configuration`

- `Tests/Main.lean` reads an optional `LEAN_TEST_SEED` environment variable into `Plausible.Configuration` (`{ numInst := 100, maxSize := 50, randomSeed := seed }`).
- When unset, `Plausible` samples system entropy and logs the seed on failure; when set, `lake test` replays the exact generator stream deterministically.
- Because every domain type implements `Shrinkable` and `Repr`, failure logs report the minimal structural counterexample directly.

---

## 4. Design for Testability Across the Module Hierarchy

### Stratified Module Dependency & Testability Map

```text
Monoidal/
|-- Primitive/      [Tier 1 & 3] Quiver, HasId, HasComp, IsAssociative, IsUnital
|-- Morphism/       [Tier 1 & 3] Iso, Mono, Epi (cancellation without full Cat)
|-- Functor/        [Tier 1 & 3] PrefunctorObj -> Prefunctor -> Semifunctor -> Functor
|-- NatTrans/       [Tier 1 & 3] Components -> Naturality -> Vertical/Horizontal -> Godement
|-- Product/        [Tier 1 & 4] C x D, Bifunctor B x C => D, rfl diamond probes
|-- Coherence/      [Tier 1, 3, 4] Tensor, Associator, Unitors, Pentagon, Triangle, Kelly
|   `-- BinaryWords/ [Tier 2 & 4] Inductive Word, rank metric rho(w), FreeCategory W
|-- InternalMonoid/ [Tier 1 & 3] MonoidIn B <M, mu, eta>, MonoidHom, Mon_B, forgetful U
|-- Action/         [Tier 1 & 3] LeftAction M, RightAction M, cLact, regular reps
|-- Simplicial/     [Tier 2 & 3] Delta (Nat, delta_i, sigma_j), cosimplicial eqs, + bifunctor
|-- Category.lean   [Tier 1 & 4] Compatibility facades & defeq verification
`-- Preorder.lean   [Tier 2 & 3] Thin categories & ordered monoids (concrete oracles)
```

### Key Architectural Testability Mechanisms

1. **Procedural Generators for Core Models (`Simplicial`, `Preorder`, `BinaryWords`):**
   - `Simplicial`: `Arbitrary (SimplicialHom m n)` synthesizes valid weakly monotone sequences of length `m` bounded by `n` (with boundary bias for coface `delta_i` and codegeneracy `sigma_j` extremes `i = 0`, `i = n`).
   - `BinaryWords`: `Arbitrary Word` generates balanced, left-skewed, right-skewed, and unit-padded binary trees; `Shrinkable Word` collapses subtrees `w1 (x) w2` to `w1`, `w2`, or `1_M`.
   - `Preorder`: Generates dynamic reflexive-transitive relations over bounded carriers to exercise thin categories without hardcoded posets.

2. **Differential Oracles via `Evaluation.lean`:**
   - Generated paths `p1, p2 : w1 ~> w2` in `FreeCategory W` are evaluated via `Coherence/BinaryWords/Evaluation.lean` into concrete monoidal categories (`Simplicial` with ordinal addition `+` and `Preorder` ordered monoids) to verify syntactic-to-semantic coherence agreement.

3. **Definitional Equality (`rfl`) & Heartbeat Diamond Probes:**
   - Fine-grained typeclass decomposition (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsUnital`) risks elaboration diamonds when combined in `Product`, `Bifunctor`, and `Monoidal`.
   - Compile-time `example : lhs = rhs := rfl` probes under strict `set_option maxHeartbeats 20000` prove that diamonds resolve to identical kernel terms without exponential instance search.

---

## 5. Patterns vs. Anti-Patterns in `phosphene/monoidal`

### A. Polymorphic Law Harnesses vs. Hardcoded Test Cases
- **[ANTI-PATTERN] Hardcoded Concrete Test Instances & Hand-Written Fixtures:** Writing manual `#guard` or unit tests on hand-picked morphisms (e.g., only testing `delta 0 2` or a single hardcoded `Word` tree).
- **[PATTERN] Scala `Discipline` `RuleSet` + Structural `Arbitrary`/`Shrinkable`:** Define polymorphic `RuleSet`s parameterized over typeclass constraints and derive `Arbitrary` / `Shrinkable` structurally across `Product`, `Simplicial`, and `Preorder` so every algebraic law is tested across generated distributions.

### B. Formal Model Independence vs. Imperative Mutation Testing
- **[ANTI-PATTERN] Imperative Mutation Testing or Unverified Spec Assumptions:** Mutating source files or assuming that fine-grained mixins (`IsLeftUnital` vs. `IsRightUnital`) are independent without formal proof.
- **[PATTERN] Formal Separating Counter-Models in Kernel Logic:** Prove explicit negative theorems on minimal algebraic structures (e.g., a `HasComp` magma with `Not (IsAssociative)`, or a left-unital quiver with `Not (IsRightUnital)`) to formally certify non-vacuity and mixin orthogonality.

### C. Definitional Diamonds & Elaboration Budgets
- **[ANTI-PATTERN] Unchecked Typeclass Diamonds Across Decomposed Mixins:** Allowing `Category (C x D)` or `Functor.id` composition to synthesize non-defeq `HasComp` or `HasId` instances that only agree propositionally.
- **[PATTERN] Compile-Time `rfl` + `maxHeartbeats` Diamond Assertions:** Enforce `rfl` definitional equality across every diamond path under bounded heartbeats in `Tests/Diamonds.lean` during Gate 2 (`lake build`).

### D. Kernel Purity & Negative Diagnostics
- **[ANTI-PATTERN] `native_decide` or External Golden Snapshot Files:** Using `native_decide` (polluting axioms with `Lean.ofReduceBool`) or diffing compiler errors against external `.golden` text files.
- **[PATTERN] Gate 4 Axiom Audit + Inline `#guard_msgs`:** Verify `[propext, Classical.choice, Quot.sound]` programmatically via `CollectAxioms` in `lake test`, and check missing-mixin elaboration errors inline with `#guard_msgs in`.

---

## 6. Reference Patterns for `phosphene/monoidal`

### Pattern 1: Scala `Discipline`-Style `RuleSet` Harness (`Tests/Discipline/RuleSet.lean`)

```lean
import Plausible

structure PropertyCheck where
  path : String
  exec : Plausible.Configuration -> IO Bool

structure RuleSet where
  name : String
  bases : List RuleSet := []
  props : List (String × (Plausible.Configuration -> IO Bool)) := []

partial def RuleSet.flatten (rs : RuleSet) (prefixPath : String := "")
    (seen : List String := []) : List PropertyCheck × List String :=
  let currentPath := if prefixPath.isEmpty then rs.name else s!"{prefixPath}.{rs.name}"
  if seen.contains rs.name then
    ([], seen)
  else
    let seen' := rs.name :: seen
    let (baseChecks, seenAfterBases) := rs.bases.foldl
      (fun (acc, s) base =>
        let (checks, s') := base.flatten currentPath s
        (acc ++ checks, s'))
      ([], seen')
    let ownChecks := rs.props.map fun (propName, fn) =>
      { path := s!"{currentPath}.{propName}", exec := fn }
    (baseChecks ++ ownChecks, seenAfterBases)
```

### Pattern 2: Polymorphic `Associative` & `Category` `RuleSet`s (Zero Fixtures)

```lean
open Plausible

def checkProp {p : Prop} [Testable p] (cfg : Configuration) : IO Bool := do
  match ← Testable.checkIO p cfg with
  | .success _ => return true
  | .gaveUp _ => return false
  | .failure _ => return false

def semicategoryRules (C : Type u) [Quiver C] [HasComp C]
    [Arbitrary C]
    [forall X Y : C, Arbitrary (X ⟶ Y)]
    [forall X Y : C, Shrinkable (X ⟶ Y)]
    [forall X Y : C, BEq (X ⟶ Y)] : RuleSet where
  name := "Semicategory"
  props := [
    ("associative", fun cfg => checkProp (p := forall (W X Y Z : C)
        (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        ((f ≫ (g ≫ h)) == ((f ≫ g) ≫ h)) = true) cfg)
  ]

def categoryRules (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [Arbitrary C]
    [forall X Y : C, Arbitrary (X ⟶ Y)]
    [forall X Y : C, Shrinkable (X ⟶ Y)]
    [forall X Y : C, BEq (X ⟶ Y)] : RuleSet where
  name := "Category"
  bases := [semicategoryRules C]
  props := [
    ("left_unital", fun cfg => checkProp (p := forall (X Y : C) (f : X ⟶ Y),
        ((HasId.id X ≫ f) == f) = true) cfg),
    ("right_unital", fun cfg => checkProp (p := forall (X Y : C) (f : X ⟶ Y),
        ((f ≫ HasId.id Y) == f) = true) cfg)
  ]
```

### Pattern 3: Definitional Equality (`rfl`) & Heartbeat Diamond Probe

```lean
-- Gate 2 compile-time probe: verifies Product composition diamond resolves
-- definitionally (rfl) within strict elaboration heartbeat limits
section DiamondProbes
set_option maxHeartbeats 20000

example {C D : Type} [Quiver C] [HasComp C] [Quiver D] [HasComp D]
    {X1 Y1 Z1 : C} {X2 Y2 Z2 : D}
    (f1 : X1 ⟶ Y1) (g1 : Y1 ⟶ Z1) (f2 : X2 ⟶ Y2) (g2 : Y2 ⟶ Z2) :
    ((f1, f2) ≫ (g1, g2)) = (f1 ≫ g1, f2 ≫ g2) :=
  rfl

end DiamondProbes
```

### Pattern 4: Gate 4 Programmatic Axiom Audit in `Tests/Main.lean` (`lake test`)

```lean
import Lean
import Monoidal

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def auditModuleAxioms (env : Environment) (modulePrefix : Name) : IO Unit := do
  for (declName, _) in env.constants.map₁.toList do
    if modulePrefix.isPrefixOf declName then
      let (_, st) := (CollectAxioms.collect declName).run env {}
      for ax in st.axioms do
        if !allowedAxioms.contains ax then
          throw <| IO.userError s!"[GATE 4 FAIL] Forbidden axiom `{ax}` in `{declName}`"
```
