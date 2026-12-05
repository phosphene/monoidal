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
import Monoidal.InternalMonoid

universe v u

/-!
# Monoidal.Action.Basic (Actions of Internal Monoids / Modules in a Category)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §4,
"Actions", pp. 174–175), monoid representations and modules are generalized to an arbitrary
monoidal category $\mathcal{B} = \langle \mathcal{B}, \otimes, e, \alpha, \lambda, \rho \rangle$.

### Left Action (Mac Lane CWM VII.4, p. 174, Equation 1)
Given an internal monoid $M = \langle M, \mu, \eta \rangle$ in $\mathcal{B}$, a **left action**
of $M$ on an object $A \in \mathcal{B}$ is an arrow $\nu : M \otimes A \to A$ such that:

1. **Associativity of Action:**
   ```text
   M ⊗ (M ⊗ A) ────── α ──────> (M ⊗ M) ⊗ A ────── μ ⊗ 1 ──────> M ⊗ A
         │                                                         │
       1 ⊗ ν                                                       ν
         v                                                         v
       M ⊗ A ───────────────────────── ν ────────────────────────> A
   ```
   In diagrammatic composition order ($f \gg g$):
   $$\alpha_{M, M, A} \gg (\mu \otimes 1_A) \gg \nu = (1_M \otimes \nu) \gg \nu$$

2. **Unitality of Action:**
   ```text
   e ⊗ A ────── η ⊗ 1 ──────> M ⊗ A
     │                          │
     λ                          ν
     v                          v
     A ═══════════════════════> A
   ```
   In diagrammatic composition order ($f \gg g$):
   $$(\eta \otimes 1_A) \gg \nu = \lambda_A$$

### Right Action (Mac Lane CWM VII.4, p. 174)
Symmetrically, a **right action** of $M$ on $B \in \mathcal{B}$ is an arrow $\sigma : B \otimes M \to B$
such that:
$$((1_B \otimes \mu) \gg \sigma) = (\alpha_{B, M, M} \gg (\sigma \otimes 1_M) \gg \sigma)$$
$$(1_B \otimes \eta) \gg \sigma = \rho_B$$

### Regular Representations (Mac Lane CWM VII.4, p. 174)
$M$ acts on itself by multiplication $\mu : M \otimes M \to M$.
This is the **left (and right) regular representation** of $M$.
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- A left action $\nu : M \otimes A \to A$ of an internal monoid $M$ on an object $A$. -/
structure LeftAction {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) where
  carrier : B
  act : (M.carrier ⊗ carrier) ⟶ carrier
  assoc : (HasAssociator.associator M.carrier M.carrier carrier).hom ≫
          (M.mul ⊗_hom 𝟙 carrier) ≫ act =
          (𝟙 M.carrier ⊗_hom act) ≫ act
  unit : (M.unit ⊗_hom 𝟙 carrier) ≫ act = (HasUnitors.leftUnitor carrier).hom

/-- A right action $\sigma : A \otimes M \to A$ of an internal monoid $M$ on an object $A$. -/
structure RightAction {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) where
  carrier : B
  act : (carrier ⊗ M.carrier) ⟶ carrier
  assoc : (HasAssociator.associator carrier M.carrier M.carrier).hom ≫
          (act ⊗_hom 𝟙 M.carrier) ≫ act =
          (𝟙 carrier ⊗_hom M.mul) ≫ act
  unit : (𝟙 carrier ⊗_hom M.unit) ≫ act = (HasUnitors.rightUnitor carrier).hom

/-- The left regular representation of a monoid M acting on its own carrier by multiplication. -/
def leftRegular {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : LeftAction M where
  carrier := M.carrier
  act := M.mul
  assoc := M.assoc
  unit := M.left_unit

/-- The right regular representation of a monoid M acting on its own carrier by multiplication. -/
def rightRegular {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : RightAction M where
  carrier := M.carrier
  act := M.mul
  assoc := M.assoc
  unit := M.right_unit

end Monoidal.Action
