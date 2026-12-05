import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators
import Monoidal.Simplicial.Identities
import Monoidal.Simplicial.Monoidal
import Monoidal.Simplicial.UniversalMonoid

/-!
# Monoidal.Simplicial (Mac Lane Chapter VII §5 The Simplicial Category Δ)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §5:
  "The Simplicial Category", pp. 175–180.
- Central role in algebraic topology (simplicial sets, homology) and category theory:
  $\Delta$ is the category of finite ordinals and order-preserving maps, the strict monoidal category
  under ordinal addition $+$, and the carrier of the **universal monoid** $1$.

## Module Layout
- `Basic`: Objects $\mathbb{N}$ (finite ordinals $\{0, \dots, n-1\}$), weakly monotone maps `SimplicialHom m n`,
  extensionality, identity, composition, and `Category Nat` instance.
- `Operators`: Coface maps `delta n i : n ⟶ n + 1` (omitting $i$) and codegeneracy maps `sigma n j : n + 1 ⟶ n` (doubling $j$).
- `Identities`: Formal proofs of Mac Lane's fundamental cosimplicial identities:
  * `delta_comp_delta`: $\delta_i \gg \delta_j = \delta_{j-1} \gg \delta_i$ for $i < j$ (Mac Lane CWM VII.5.11)
  * `delta_sigma_same`: $\delta_i \gg \sigma_i = \text{id}$ (Mac Lane CWM VII.5.13)
  * `delta_sigma_succ`: $\delta_{i+1} \gg \sigma_i = \text{id}$ (Mac Lane CWM VII.5.13)
- `Monoidal`: Ordinal addition bifunctor $+ : \Delta \times \Delta \⥤ \Delta$ and `HasTensor Nat` instance.
- `UniversalMonoid`: The universal monoid $1 \in \Delta$ with multiplication $\mu = \sigma_0 : 2 \to 1$
  and unit $\eta = \delta_0 : 0 \to 1$, proving terminal uniqueness into $1$.
-/
