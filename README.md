# `phosphene/monoidal`

> Sovereign, first-principles formalization of monoidal category theory in Lean 4. Built from primary mathematical literature (Saunders Mac Lane, G. M. Kelly, Roger Godement, Samuel Eilenberg) under strict Phosphene Discrete Form Theory (DFT) verification gates and 5-tier testing pyramid. Zero Mathlib dependency.

[![Build & Verify](https://github.com/phosphene/monoidal/actions/workflows/build.yml/badge.svg)](https://github.com/phosphene/monoidal/actions)

---

## Conceptual Invariants & Architectural Design

Most category theory libraries in proof assistants bundle identity, composition, and their respective laws into monolithic structures (e.g. `CategoryStruct` / `Category`). 

`phosphene/monoidal` enforces an **atomic decomposition of algebraic operations and categorical laws**:
1. **Separation of Operations from Laws:**
   - Operational typeclasses (`Quiver`, `HasId`, `HasComp`) define arrows, identities (`𝟙`), and composition (`≫`) without postulating equations.
   - Property typeclasses (`IsAssociative`, `IsLeftUnital`, `IsRightUnital`, `IsUnital`) isolate individual axioms into smallest units of reason.
   - Semicategories (`Semicategory`), magmoidal quivers (`Magmoidal`), and unital systems can be tested and verified independently prior to assuming full categories.
2. **Mac Lane Literature Fidelity:**
   - Direction of the associator natural isomorphism follows Mac Lane's canonical convention in *Categories for the Working Mathematician* (CWM 1971, Chapter VII, §1, p. 162):
     $$\alpha_{A, B, C} : A \otimes (B \otimes C) \xrightarrow{\sim} (A \otimes B) \otimes C$$
   - Diagrams commute in diagrammatic order ($f \gg g$).
3. **Scala `Discipline` Law Harnesses & Zero Hardcoded Fixtures:**
   - Algebraic law verification follows polymorphic `RuleSet` DAG hierarchies (modeled after Scala `Discipline` / Typelevel `Cats-Laws`).
   - Morphisms and categorical structures are synthesized via `Plausible.Arbitrary` and `Plausible.Shrinkable` with differential oracles and formal separating models rather than hand-coded fixtures.
4. **Phosphene DFT Verification Standards:**
   - **Gate 1:** Source hygiene & 7-bit ASCII standard check (zero unreferenced source leaks).
   - **Gate 2:** Tiers 1–5 compile-time build, `#guard` evaluations, and kernel proofs via `lake build`.
   - **Gate 3:** Tier 3 runtime integration test suite via `lake test`.
   - **Gate 4:** Tier 5 axiom footprint audit (`#print axioms`), strictly enforcing **zero `sorryAx`** and **zero `Lean.ofReduceBool`** (rejecting `native_decide`).
5. **Lean 4 Pure Kernel:**
   - Lean `4.36.0` + Lake `5.0.0` + Batteries + Aesop + Plausible.
   - Strictly **no Mathlib dependency**.

---

## The 5-Tier Verification Pyramid

```text
               /\
              /  \
             /    \   TIER 5: AXIOM AUDIT & KERNEL SOUNDNESS
            /------\  - Gate 4: #print axioms audit (zero sorryAx, zero Lean.ofReduceBool)
           /        \
          /----------\  TIER 4: SYNTACTIC COHERENCE & DEFEQ DIAMONDS
         /            \ - BinaryWords rank metric rho(w), p1 = p2
        /              \ - rfl + maxHeartbeats diamond probes
       /----------------\  TIER 3: DISCIPLINE RULESETS & LAKE TEST
      /                  \ - Gate 3: lake test (@[test_driver])
     /                    \ - Hierarchical RuleSet DAG execution
    /----------------------\  TIER 2: PROCEDURAL PROPERTY FALSIFICATION
   /                        \ - Arbitrary / Shrinkable generators (Plausible)
  /                          \ - Differential oracles (Delta / Preorder)
 /----------------------------\  TIER 1: ATOMIC PRIMITIVE KERNEL PROOFS
/                              \ - Gate 2: lake build (Quiver -> Kelly)
/________________________________\ - Formal separating counter-models
```

Detailed specification available in [`docs/TESTING_DFT.md`](docs/TESTING_DFT.md).

---

## Repository Structure & Modules

```text
Monoidal/
├── Primitive/                     -- Atomic categorical operations and laws
│   ├── Quiver.lean                -- Quiver (Obj, Hom : Obj → Obj → Type)
│   ├── Identity.lean              -- HasId (𝟙 X : X ⟶ X)
│   ├── Composition.lean           -- HasComp (≫)
│   ├── Associativity.lean         -- IsAssociative (f ≫ (g ≫ h) = (f ≫ g) ≫ h)
│   └── Unitality.lean             -- IsLeftUnital, IsRightUnital, IsUnital
│
├── Morphism/                      -- Invertibility and cancellation classes
│   ├── Iso.lean                   -- Morphism isomorphism (hom, inv, hom_inv_id, inv_hom_id)
│   ├── Mono.lean                  -- Monomorphisms (IsMono: f ≫ g1 = f ≫ g2 → g1 = g2)
│   └── Epi.lean                   -- Epimorphisms (IsEpi: g1 ≫ f = g2 ≫ f → g1 = g2)
│
├── Functor/                       -- Stratified mapping primitives
│   ├── ObjectMap.lean             -- Object mapping (PrefunctorObj)
│   ├── ArrowMap.lean              -- Arrow mapping (Prefunctor)
│   ├── PreservesComp.lean         -- Semicategory functors (Semifunctor)
│   ├── PreservesId.lean           -- Unital functors
│   └── Basic.lean                 -- Functor F : C ⥤ D
│
├── NatTrans/                      -- 2-Category structure of Functors
│   ├── Components.lean            -- Natural transformation families
│   ├── Naturality.lean            -- Naturality square commutativity
│   ├── Vertical.lean              -- Vertical composition (α ⊟ β)
│   ├── Horizontal.lean            -- Horizontal composition (α ◫ β)
│   ├── Interchange.lean           -- Godement (1958) 2-calculus interchange law
│   └── Iso.lean                   -- Natural isomorphisms (NatIso)
│
├── Product/                       -- Product categories and bifunctors
│   ├── Basic.lean                 -- Product category C × D
│   └── Bifunctor.lean             -- Bifunctors B × C ⥤ D and Mac Lane factorization
│
├── Coherence/                     -- Mac Lane CWM Chapter VII §1–§2 Coherence
│   ├── Tensor.lean                -- HasTensor (⊗ : B × B ⥤ B) and unit object (𝟙_M)
│   ├── Associator.lean            -- HasAssociator (α : a ⊗ (b ⊗ c) ≅ (a ⊗ b) ⊗ c)
│   ├── Unitors.lean               -- HasUnitors (λ : 𝟙_M ⊗ a ≅ a, ρ : a ⊗ 𝟙_M ≅ a)
│   ├── Pentagon.lean              -- Mac Lane pentagonal coherence 5-cycle (VII.1.5)
│   ├── Triangle.lean              -- Mac Lane triangular unit coherence (VII.1.7)
│   ├── Kelly.lean                 -- Kelly (1964) derivation of λ_𝟙 = ρ_𝟙
│   └── BinaryWords/               -- Mac Lane (1971, VII.2) Syntactic Coherence Engine
│       ├── Syntax.lean            -- Inductive Word, length, rank metric ϱ(w)
│       ├── FreeCategory.lean      -- Free category W on (-), coherence theorem p1 = p2
│       └── Evaluation.lean        -- Functorial object evaluation w ↦ w_b
│
├── InternalMonoid/                -- Mac Lane CWM Chapter VII §3 Internal Monoids
│   ├── Basic.lean                 -- MonoidIn B carrying ⟨M, μ, η⟩, assoc & unit diagrams
│   ├── Morphism.lean              -- MonoidHom preserving μ and η
│   └── Category.lean              -- Category (MonoidIn B) forming Mon_B & forgetful functor U
│
├── Action/                        -- Mac Lane CWM Chapter VII §4 Actions & Modules
│   ├── Basic.lean                 -- LeftAction M, RightAction M, regular representations
│   └── Morphism.lean              -- LeftActionHom, Category (LeftAction M) forming cLact, U : cLact ⥤ B
│
├── Simplicial/                    -- Mac Lane CWM Chapter VII §5 The Simplicial Category Δ
│   ├── Basic.lean                 -- Finite ordinals Nat, weakly monotone maps SimplicialHom
│   ├── Operators.lean             -- Coface maps δ_i (omitting i) & codegeneracy maps σ_j (doubling j)
│   ├── Identities.lean            -- Mac Lane cosimplicial identities (Eq. 11 & 13)
│   ├── Monoidal.lean              -- Ordinal addition bifunctor + : Δ × Δ ⥤ Δ (strict monoidal)
│   └── UniversalMonoid.lean       -- Universal monoid 1 ∈ Δ (μ = σ_0, η = δ_0)
│
├── Category.lean                  -- Category typeclass and legacy compatibility facades
└── Preorder.lean                  -- Thin categories, preorders, and ordered monoids
```

---

## Documentation

- **[`docs/TESTING_DFT.md`](docs/TESTING_DFT.md)** — The 5-Tier Verification Pyramid, 4 Phosphene DFT Gates, Scala `Discipline` `RuleSet` design, and `Plausible` procedural generators.
- **[`docs/ARCHITECTURE.md`](docs/ARCHITECTURE.md)** — Detailed architectural specification, atomic decomposition rationale, Godement 2-calculus, and Mac Lane coherence.
- **[`docs/STANDARDS.md`](docs/STANDARDS.md)** — Operational gate definitions and failure conditions.

---

## Verifying Locally

Ensure Lean `4.36.0` and Lake are in your `PATH` (or configured via `ELAN_HOME`):

```bash
# Run all four verification gates
./scripts/verify.sh
```

Or step-by-step:

```bash
# 1. Compile all modules and evaluate compile-time #guard assertions
lake build

# 2. Run runtime test suite
lake test

# 3. Axiom audit (verifies zero sorryAx, zero Lean.ofReduceBool)
./scripts/audit-axioms.sh
```

---

## Primary Literature References

- **Eilenberg, S., & Mac Lane, S.** (1945). *General Theory of Natural Equivalences*. Transactions of the American Mathematical Society, 58(2), 231–294.
- **Godement, R.** (1958). *Topologie algébrique et théorie des faisceaux*. Hermann, Paris. (Godement five rules and 2-calculus interchange law).
- **Kelly, G. M.** (1964). *On the MacLane Conditions for Bicategories of Associativity*. Journal of Algebra, 1(4), 397–402. (Derivation of unit coherence redundancies from the pentagon).
- **Mac Lane, S.** (1963). *Natural Associativity and Commutativity*. Rice University Studies, 49(4), 28–46.
- **Mac Lane, S.** (1971). *Categories for the Working Mathematician*. Graduate Texts in Mathematics, Vol. 5. Springer-Verlag. (Chapter VII: "Monoids", pp. 161–180).
