# Architecture & Design Rationale: `phosphene/monoidal`

## 1. Grounding Principles

The `phosphene/monoidal` library provides a pure, first-principles formalization of monoidal category theory in Lean 4. It is engineered to adhere to four core tenets:

1. **Literature Fidelity:** Every definition, directional convention, and coherence diagram corresponds strictly to primary literature citations (primarily Saunders Mac Lane's *Categories for the Working Mathematician*, 1971, Chapter VII).
2. **Fine-Grained Orthogonality:** No two distinct algebraic concepts are bundled together. Identities exist independently of composition; composition exists independently of associativity; categories exist independently of monoidal structure.
3. **Discrete Form Theory (DFT) Compliance:** All proofs are machine-checked by the Lean 4 kernel without external axioms or unverified assertions (`sorry`, `Lean.ofReduceBool`).
4. **Zero Heavyweight Dependencies:** The core `Monoidal/` library depends exclusively on Lean 4's pure kernel (`Init` / `Lean.Elab.Tactic.Basic` in `Meta/` & `Tactics/`), completely decoupled from Mathlib and Aesop. `Batteries` (linting) and `Plausible` (property testing & falsification) are isolated strictly to `Tests/`.

---

## 2. Atomic Categorical Hierarchy (`Monoidal.Primitive`)

Traditional category theory libraries frequently define a category as a single structure bundling arrows, identities, composition, and associativity/unitality axioms:

```lean
-- Traditional monolithic pattern
structure Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id (X : Obj) : Hom X X
  comp {X Y Z : Obj} : Hom X Y → Hom Y Z → Hom X Z
  id_comp : ...
  comp_id : ...
  assoc : ...
```

In `phosphene/monoidal`, this is decomposed into independent operational and equational layers:

```text
              [Quiver]
             /        \
         [HasId]     [HasComp]
            │            │
            │     [IsAssociative]
            │            │
            │     [Semicategory]
             \          /
       [IsLeftUnital] [IsRightUnital]
              \        /
              [IsUnital]
                  │
              [Category]
```

### Operational Classes
- `Quiver Obj`: Assigns arrow types `X ⟶ Y` between objects $X, Y \in \text{Obj}$.
- `HasId Obj`: Assigns the identity arrow `𝟙 X : X ⟶ X`.
- `HasComp Obj`: Provides diagrammatic composition `f ≫ g : X ⟶ Z` for $f : X ⟶ Y$ and $g : Y ⟶ Z$.

### Equational / Axiomatic Classes
- `IsAssociative Obj`: States $(f ≫ g) ≫ h = f ≫ (g ≫ h)$.
- `IsLeftUnital Obj`: States $𝟙 X ≫ f = f$.
- `IsRightUnital Obj`: States $f ≫ 𝟙 Y = f$.
- `IsUnital Obj`: Combines left and right unitality.
- `Semicategory Obj`: Combines `Quiver`, `HasComp`, and `IsAssociative` (enabling semigroup-like structures without identities).
- `Category Obj`: Combines `Semicategory`, `HasId`, and `IsUnital`.

---

## 3. Natural Transformations & 2-Calculus (`Monoidal.NatTrans`)

The 2-category structure of functors and natural transformations is formalized in `Monoidal.NatTrans`:
- **Components:** $\tau : F \Longrightarrow G$ assigns arrows $\tau_X : F(X) \⟶ G(X)$.
- **Naturality:** Commutativity of $F(f) ≫ \tau_Y = \tau_X ≫ G(f)$.
- **Vertical Composition ($\tau_1 \⊟ \tau_2$):** Composition within the same functor category $[C, D]$.
- **Horizontal Composition ($\tau \mathbin{\square} \sigma$):** Composition across composed functors $(F \circ H) \Longrightarrow (G \circ K)$.
- **The Godement Interchange Law:** Proved as a kernel theorem:
  $$(\alpha_1 \mathbin{\square} \beta_1) \⊟ (\alpha_2 \mathbin{\square} \beta_2) = (\alpha_1 \⊟ \alpha_2) \mathbin{\square} (\beta_1 \⊟ \beta_2)$$

---

## 4. Mac Lane Monoidal Coherence (`Monoidal.Coherence`)

Following Mac Lane (CWM 1971, Chapter VII):

### Directional Convention
Mac Lane defines the associator natural isomorphism $\alpha$ from right-associated to left-associated objects:
$$\alpha_{A, B, C} : A \otimes (B \otimes C) \xrightarrow{\sim} (A \otimes B) \otimes C$$
`phosphene/monoidal` follows this literature convention exactly.

### Pentagon & Triangle Coherence
- **The Pentagon Diagram (`Monoidal.Coherence.Pentagon`):**
  Commutativity of the 5-cycle for any quadruplet $A, B, C, D$:
  $$\alpha_{A \otimes B, C, D} \circ \alpha_{A, B, C \otimes D} = (\alpha_{A, B, C} \otimes 1_D) \circ \alpha_{A, B \otimes C, D} \circ (1_A \otimes \alpha_{B, C, D})$$
- **The Triangle Diagram (`Monoidal.Coherence.Triangle`):**
  $$\alpha_{A, I, C} \gg (\rho_A \otimes 1_C) = 1_A \otimes \lambda_C$$
- **Kelly's Redundancy Reduction (`Monoidal.Coherence.Kelly`):**
  Following G. M. Kelly (1964), we prove in any general `MonoidalCategory` (not merely strict ones) that `kelly_right_unitor_tensor`, `kelly_left_unitor_tensor`, and `kelly_unit_coherence` ($\lambda_I = \rho_I$) follow directly from Pentagon and Triangle.
- **Braiding & Symmetry (`Monoidal.Coherence.Braiding`):**
  In any `BraidedMonoidalCategory`, `braiding_right_unitor`, `braiding_left_unitor`, and the Yang–Baxter equation (`yang_baxter`) are kernel theorems; `SymmetricMonoidalCategory` adds only involutivity ($\gamma_{a,b} \gg \gamma_{b,a} = 1$).

### Binary Words Syntactic Engine (`Monoidal.Coherence.BinaryWords`)
Following Mac Lane CWM VII.2 (pp. 165–170):
- **Autonomous Ground Syntax (`Monoidal.Ground.Word`):** Inductive `Word` (`unit`, `var`, `tensor u w`), `length`, rank metric `rank`, and `leftNormalForm`.
- **Syntactic Paths & Evaluation (`WordPath`, `evalPath`):** Free syntactic path language generated by associators, unitors, inverses, tensoring, and composition, evaluated into any `MonoidalCategory`.
- **Mac Lane Coherence Theorem (`mac_lane_coherence`):** Any two parallel syntactic coherence paths evaluate to the exact same morphism in every `MonoidalCategory B`:
  $$\forall (b : B) \, \{v \, w : \text{Word}\} \, (p_1 \, p_2 : \text{WordPath} \; v \; w), \; \text{evalPath} \; b \; p_1 = \text{evalPath} \; b \; p_2$$

---

## 5. Internal Monoids & Actions (`Monoidal.InternalMonoid`, `Monoidal.Action`)

- **Internal Monoid (`MonoidIn B`):** Carrier object $M \in \mathcal{B}$ equipped with multiplication $\mu : M \otimes M \to M$ and unit $\eta : e \to M$ satisfying Mac Lane's diagrams (1) and (2).
- **Category of Monoids ($\mathbf{Mon}_{\mathcal{B}}$):** Monoid homomorphisms preserving multiplication and unit, forming a category with a canonical forgetful functor $U : \mathbf{Mon}_{\mathcal{B}} \⥤ \mathcal{B}$.
- **Actions and Modules (`LeftAction M`, `RightAction M`):** Morphisms $\nu : M \otimes A \to A$ satisfying action associativity and unitality. Includes formal proofs of the **left and right regular representations** ($M$ acting on itself by $\mu$) and the category $M\text{-}\mathbf{LAct}$.

---

## 6. Autonomous Ordinal Ground & Simplicial Return (`Monoidal.Ground.Ordinal`, `Monoidal.Return.SimplexCat`)

Following Mac Lane CWM VII.5 (pp. 175–180):
- **Tier I Ground (`Monoidal.Ground.Ordinal`):** Zero category imports. `OrdMap m n` (computable `DecidableEq`/`BEq`), coface maps `delta` ($\delta_i^n$) and codegeneracy maps `sigma` ($\sigma_j^n$), **all 5 cosimplicial identities** (`delta_comp_delta`, `sigma_comp_sigma`, `delta_sigma_lt`, `delta_sigma_same`, `delta_sigma_succ`, `delta_sigma_gt`), and ordinal addition `addMap`.
- **Tier V Return (`Monoidal.Return.SimplexCat`, `UniversalMonoid`):** Collision-free wrapper `Simplex` (avoiding global `Quiver Nat`) equipped with a full `MonoidalCategory Simplex` instance and the genuine `universalMonoid : MonoidIn Simplex` ($\mathbf{1} \in \Delta$, $\mu = \sigma_0$, $\eta = \delta_0$).

---

## 7. Special Limits & Categorical Fubini (`Monoidal.Limit`)

Following Mac Lane CWM IX:
- Opposite categories (`Cᵒᵖ`), filtered categories (`IsFiltered`), dinatural transformations, ending/coending wedges, ends/coends (`EndOf`, `CoendOf`), parametric inner ends (`innerEndFunctor`), and Mac Lane's **Categorical Fubini Theorem** (`iteratedEndIsoDoubleEnd : ∫_p ∫_c S ≅ ∫_{(p,c)} S` and `doubleEndSwapIso : ∫_{(p,c)} S ≅ ∫_{(c,p)} S_swap`), plus the concrete bijection `Nat(F, G) ≃ ∫_c Hom(Fc, Gc)` in `Monoidal.Return.NatTransEnd`.
