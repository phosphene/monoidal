# Law-Checking Genealogy & Architectural Rationale: From `Discipline` to Atomic `Laws`

## Pure 7-Bit ASCII Architectural Reference
**Author:** Phosphene Systems Research (Flow & Ed Phil)  
**Status:** Living / Architectural Decision Record  
**Target:** `phosphene/monoidal` (Lean 4.36.0, Lake 5.0.0; pure Lean core, Batteries & Plausible strictly in `Tests/`)

---

## 1. Executive Summary & Problem Formulation

In designing property-based testing and Design for Testability (DFT) for `phosphene/monoidal`,
we evaluated two competing paradigms from typed functional programming:

1. **The Scala/Typelevel `Discipline` Model (`RuleSet` DAG Flattening):**
   Inheritance trees of algebraic laws reified into dynamic DAGs, flattened into linear test
   queues via recursive accumulator traversal (`RuleSet.flatten`) and string-based deduplication.
2. **The Haskell `checkers` / `quickcheck-classes` Model (Atomic Non-Inheriting `Laws`):**
   Radically decoupled, non-inheriting law packets (`Laws = { typeclass : String, properties : List (String × Prop) }`)
   where structural relationships belong strictly to the compiler's typeclass system, and each
   law packet tests only its own algebraic delta.

Through close architectural discussion, we recognized that **reifying a shadow DAG of algebraic
theories into test data structures violates the Single Source of Truth**, introduces redundant
graph-traversal complexity, and creates tightly coupled evolution between the mathematical
definitions and the test harness.

This document traces the 25-year genealogy of algebraic law testing, compares the trade-offs,
and formalizes the atomic `Laws` architecture for Lean 4.

---

## 2. Historical Genealogy: 2000 to Present

```text
2000: QuickCheck (Claessen & Hughes)
      │  Separation of Data Generator (Arbitrary), Shrinking, and Predicate (Property)
      │
2008: Checkers (Conal Elliott)
      │  TestBatch = (String, [(String, Property)])
      │  EqProp (Observational / denotational equality under testing)
      │  Zero hierarchy engine: tests were flat, orthogonal batches
      │
      ├──────────────────────────────────────────┐
      │                                          │
2012-2015: Scala `Discipline` (Hupel / Typelevel)│ 2018: quickcheck-classes (Andrew Martin et al.)
      │  RuleSet with `parents : Seq[RuleSet]`   │  Explicitly rejected the Scala shadow DAG
      │  `RuleSet.flatten` with `seen` strings   │  data Laws = Laws String [(String, Property)]
      │  Invented for JUnit/ScalaTest queues     │  Non-inheriting: Monoid tests only identity
      │  Coupled to Scala 2 runtime limitations  │  Compiler typeclasses are sole source of truth
      │                                          │
      └──────────────────────────────────────────┴────────────────────────────────┐
                                                                                  │
2026: Phosphene / Monoidal (Lean 4 DTT) ───────────────────────────────────────────┘
      Lean 4 brings something absent in both Haskell and Scala:
      A foundational PROOF KERNEL alongside property falsification.
      Division of labor:
      - Kernel theorems (Tiers 1, 4, 5) prove universal validity with zero axioms.
      - Atomic `Laws` packets (Tiers 2, 3) test runtime decidability & differential oracles.
```

### Phase 1: QuickCheck & Conal Elliott's `checkers` (2000–2008)
- **Koen Claessen & John Hughes (ICFP 2000):** Introduced property-based testing. They established
  the radical separation of the **generator** (`Arbitrary`), the **shrinker** (`Shrinkable`), and
  the **invariant oracle** (`Property`).
- **Conal Elliott (2008):** In `Test.QuickCheck.Checkers`, Elliott noticed that categorical
  and algebraic laws cannot be tested with structural `Eq`. Morphisms, functions, and continuous
  structures require **observational equality** (`EqProp`). Elliott organized laws into
  `TestBatch = (String, [(String, Property)])`. He deliberately **did not build a hierarchy
  traversal engine**: a batch was simply an atomic, named collection of properties.

### Phase 2: The Scala Bifurcation: Typelevel `Discipline` (2012–2015)
In the Scala ecosystem (Spire, Scalaz, and later Typelevel Cats), Lars Hupel and contributors
encountered severe platform limitations:
1. Scala 2 had no proof assistant or formal kernel.
2. Scala 2's runtime reflection over typeclass hierarchies was erased and fragile.
3. Test runners (ScalaTest, Specs2, JUnit) were linear execution queues requiring test names
   up front.

To bridge this gap, `Discipline` invented `RuleSet`:
```scala
trait RuleSet {
  def name: String
  def bases: Seq[(String, RuleSet)]
  def props: Seq[(String, Prop)]
  def flatten: Seq[(String, Prop)] = ... // walks tree, tracks `seen` strings
}
```
`flatten` linearized the inheritance tree into a flat list for JUnit, using a mutable set of
strings to skip previously seen ancestor rules in diamond hierarchies (e.g. `Monoid` $\to$ `Semigroup`).

### Phase 3: The Haskell Refinement: `quickcheck-classes` (2018)
When Andrew Martin, chessai, and contributors built `quickcheck-classes` and `quickcheck-classes-base`,
they reviewed the Scala `Discipline` approach and rejected the shadow DAG:
```haskell
data Laws = Laws
  { lawsTypeclass  :: String
  , lawsProperties :: [(String, Property)]
  }
```
In `quickcheck-classes`:
- `semigroupLaws` tests associativity.
- `monoidLaws` tests **only** left and right identity. It does **not** test associativity.
- `lawsCheck` executes a single `Laws` packet.
- If a user wishes to test a type against `Monoid`, they write:
  ```haskell
  main = do
    lawsCheck (semigroupLaws (Proxy @MyType))
    lawsCheck (monoidLaws (Proxy @MyType))
  ```
The compiler's typeclass system enforces that `Monoid a` requires `Semigroup a`. There is
no duplicate execution because each packet tests only its own stratum.

---

## 3. Structural Comparison: `Discipline` vs. `quickcheck-classes`

| Dimension | Scala `Discipline` (`RuleSet`) | Haskell `quickcheck-classes` (`Laws`) |
| :--- | :--- | :--- |
| **Data Representation** | Recursive tree with `bases : List RuleSet` | Flat record: `String` + `List (String × Prop)` |
| **Hierarchy Management** | Reified shadow DAG in test code | Delegated entirely to compiler typeclasses |
| **Deduplication** | Stringly-typed `seen` list in `flatten` | Structural: each packet tests only its delta |
| **Failure Semantics** | Linear queue running all tests | Independent law bundles |
| **Coupling** | Tightly coupled to typeclass evolutions | Loosely coupled; isolated per typeclass |
| **Implementation Footprint** | Complex (DAG traversal, path prefixes) | Minimal (pure list of pairs, no traversal) |

---

## 4. The Lean 4 Reality: Proof Kernel Meets Property Falsification

In both Scala and Haskell, property-based testing carries the entire burden of correctness
because neither language has an integrated proof kernel.

In `phosphene/monoidal`, the epistemic situation is fundamentally different:
1. **Theorems are Proven (Tiers 1, 4, 5):**
   In `Monoidal.Primitive`, `IsAssociative.assoc` is a machine-checked theorem.
   In `Monoidal.Ground.Ordinal`, all 5 cosimplicial identities (`delta_comp_delta`, `sigma_comp_sigma`,
   `delta_sigma_lt`, `delta_sigma_same`, `delta_sigma_succ`, `delta_sigma_gt`) are proved with
   **strictly zero forbidden axioms** (`sorryAx = 0`).
2. **What Does Runtime Sampling Actually Test?**
   When `Plausible` samples random morphisms $f, g, h$ at runtime in `lake test`, it does not
   establish mathematical validity (which the kernel already settled). It verifies:
   - That `BEq` implementations and computational reflection match propositional equivalence.
   - That C code generated by Lean's compiler executes without runtime fault.
   - That syntactic models (`BinaryWords.Word`) converge under differential evaluation oracles.

Therefore, building a heavy, reified shadow DAG inside test data structures would be a
profound misallocation of complexity. The Lean typeclass system is already a verified,
cycle-free DAG.

---

## 5. The Phosphene Atomic `Laws` Architecture

### A. The Core Data Model (`Tests/Laws/Core.lean`)

```lean
import Plausible

namespace Phosphene.Testing

/-- A single named property check executable by Plausible. -/
structure PropertyTest where
  name : String
  run  : Plausible.Configuration → IO Bool

/-- An atomic, non-inheriting law bundle for a single typeclass stratum.
    Following Conal Elliott (2008) and Andrew Martin (2018), `Laws` does NOT
    contain parent `Laws`. It tests strictly the equational obligations
    introduced by this specific typeclass. -/
structure Laws where
  typeclass  : String
  properties : List PropertyTest

/-- Execute a single property test under a given Plausible configuration. -/
def checkProp {p : Prop} [Plausible.Testable p]
    (cfg : Plausible.Configuration) : IO Bool := do
  match ← Plausible.Testable.checkIO p cfg with
  | .success _ => return true
  | .gaveUp _  => return false
  | .failure _ => return false

/-- Driver: execute all properties in a Laws packet. -/
def lawsCheck (laws : Laws) (cfg : Plausible.Configuration) : IO Bool := do
  IO.println s!"=== Checking Laws: {laws.typeclass} ==="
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

### B. Atomic Law Packets (Zero Shadow DAG)

Each typeclass stratum in `Monoidal/` defines its own isolated law packet.
None of them re-test their prerequisites.

```lean
import Monoidal.Primitive
import Tests.Laws.Core

namespace Phosphene.Testing.Laws

open Phosphene.Testing
open Monoidal.Primitive

/-- Laws introduced strictly by `IsAssociative`. Does not test identities. -/
def associativeLaws (C : Type u) [Quiver C] [HasComp C]
    [Plausible.Arbitrary C]
    [∀ X Y : C, Plausible.Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Plausible.Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsAssociative"
  properties := [
    ⟨"associative", fun cfg => checkProp (p := ∀ (W X Y Z : C)
        (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        ((f ≫ (g ≫ h)) == ((f ≫ g) ≫ h)) = true) cfg⟩
  ]

/-- Laws introduced strictly by `IsLeftUnital`. -/
def leftUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [Plausible.Arbitrary C]
    [∀ X Y : C, Plausible.Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Plausible.Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsLeftUnital"
  properties := [
    ⟨"id_comp", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((𝟙 X ≫ f) == f) = true) cfg⟩
  ]

/-- Laws introduced strictly by `IsRightUnital`. -/
def rightUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [Plausible.Arbitrary C]
    [∀ X Y : C, Plausible.Arbitrary (X ⟶ Y)]
    [∀ X Y : C, Plausible.Shrinkable (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsRightUnital"
  properties := [
    ⟨"comp_id", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((f ≫ 𝟙 Y) == f) = true) cfg⟩
  ]

end Phosphene.Testing.Laws
```

### C. Composing Law Suites at the Call Site

When testing a concrete category (like `Mat2Obj`), the test driver
explicitly sequences the orthogonal law packets:

```lean
def testMat2Category (cfg : Plausible.Configuration) : IO Bool := do
  let p1 ← lawsCheck (associativeLaws Mat2Obj) cfg
  let p2 ← lawsCheck (leftUnitalLaws Mat2Obj) cfg
  let p3 ← lawsCheck (rightUnitalLaws Mat2Obj) cfg
  return p1 && p2 && p3
```

- **Zero Duplication:** Associativity is tested exactly once.
- **Zero Shadow Traversal:** No `RuleSet.flatten`, no recursion, no visited sets.
- **Total Transparency:** If `associativeLaws` fails, it is immediately obvious where the
  fault lies without tracing a synthetic DAG path.

---

## 6. Formal Separating Models (Orthogonality Over Mutation)

In place of imperative mutation testing, algebraic independence of decomposed mixins is
established by **formal counter-models** proved directly in the Lean 4 kernel:

1. **`HasComp` Without `IsAssociative` (`SubMagmaObj`):**
   A 1-object wrapper quiver where arrows are `Int` and composition is subtraction ($x \ominus y = x - y$).
   Proves: `HasComp SubMagmaObj` alongside `¬ IsAssociative`.
2. **`HasId + HasComp` Left-Unital But Not Right-Unital (`RightProjObj`):**
   A 1-object wrapper quiver where composition is projection to the second argument ($f \gg g = g$) and
   identity is $0$. Then $0 \gg g = g$ (left unital), but $f \gg 0 = 0 \ne f$ (not right unital).
   Proves: `IsLeftUnital RightProjObj` alongside `¬ IsRightUnital`.
   (Plus 5 further separating models in `Tests/Models/Independence.lean` covering right-without-left unitality,
   associator without Pentagon, unitors without Triangle, braided without symmetric, and non-filtered categories.)

These counter-models guarantee that our fine-grained typeclasses are non-vacuous,
strictly independent, and minimal.

---

## 7. Conclusion & Next Steps

By following the **Haskell `quickcheck-classes` lineage**:
- We eliminate the need for `RuleSet.flatten` and shadow hierarchy management.
- We retain the full power of `Plausible` procedural generation for dependent morphisms.
- We honor the foundational division of labor between Lean's kernel proofs and empirical tests.
