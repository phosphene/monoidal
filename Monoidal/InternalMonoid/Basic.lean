import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence

universe v u

/-!
# Monoidal.InternalMonoid.Basic (Monoids Internal to a Monoidal Category)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §3,
"Monoids", pp. 170–174), the concept of an algebraic monoid is generalized to an arbitrary
monoidal category $\mathcal{B} = \langle \mathcal{B}, \otimes, e, \alpha, \lambda, \rho \rangle$.

### Definition (Mac Lane CWM VII.3, p. 170)
A **monoid** in $\mathcal{B}$ is a triple $\langle M, \mu, \eta \rangle$, where:
- $M \in \text{Obj}(\mathcal{B})$ is the carrier object.
- $\mu : M \otimes M \to M$ is the multiplication arrow.
- $\eta : e \to M$ is the unit arrow.

subject to the commutativity of:

1. **Associativity Diagram (Mac Lane CWM VII.3.1):**
   ```text
   M ⊗ (M ⊗ M) ────── α ──────> (M ⊗ M) ⊗ M ────── μ ⊗ 1 ──────> M ⊗ M
         │                                                         │
       1 ⊗ μ                                                       μ
         v                                                         v
       M ⊗ M ───────────────────────── μ ────────────────────────> M
   ```
   In diagrammatic composition order ($f \gg g$):
   $$\alpha_{M, M, M} \gg (\mu \otimes 1_M) \gg \mu = (1_M \otimes \mu) \gg \mu$$

2. **Unit Law Diagrams (Mac Lane CWM VII.3.2):**
   ```text
   e ⊗ M ────── η ⊗ 1 ──────> M ⊗ M <────── 1 ⊗ η ────── M ⊗ e
     │                          │                          │
     λ                          μ                          ρ
     v                          v                          v
     M ═══════════════════════> M <═══════════════════════ M
   ```
   In diagrammatic composition order ($f \gg g$):
   $$(\eta \otimes 1_M) \gg \mu = \lambda_M$$
   $$(1_M \otimes \eta) \gg \mu = \rho_M$$

### Canonical Instances
As Mac Lane catalogs on p. 171:
- In $\langle \mathbf{Set}, \times, 1 \rangle$: Ordinary algebraic monoids.
- In $\langle \mathbf{Ab}, \otimes, \mathbb{Z} \rangle$: Rings (unital rings).
- In $\langle K\text{-}\mathbf{Mod}, \otimes_K, K \rangle$: Associative $K$-algebras.
- In $\langle \mathcal{C}^{\mathcal{C}}, \circ, \text{Id} \rangle$: Monads on $\mathcal{C}$!
- In $\langle \mathbf{Cat}, \times, \mathbf{1} \rangle$: Strict monoidal categories!
-/

namespace Monoidal.InternalMonoid

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- An internal monoid $\langle M, \mu, \eta \rangle$ in a monoidal category $\mathcal{B}$. -/
structure MonoidIn (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] where
  carrier : B
  mul : (carrier ⊗ carrier) ⟶ carrier
  unit : 𝟙_M ⟶ carrier
  assoc : (HasAssociator.associator carrier carrier carrier).hom ≫
          (mul ⊗_hom 𝟙 carrier) ≫ mul =
          (𝟙 carrier ⊗_hom mul) ≫ mul
  left_unit : (unit ⊗_hom 𝟙 carrier) ≫ mul = (HasUnitors.leftUnitor carrier).hom
  right_unit : (𝟙 carrier ⊗_hom unit) ≫ mul = (HasUnitors.rightUnitor carrier).hom

/-- Notation: `M.M` for carrier object. -/
instance (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] : CoeSort (MonoidIn B) B where
  coe M := M.carrier

end Monoidal.InternalMonoid
