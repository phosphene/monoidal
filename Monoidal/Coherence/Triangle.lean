import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors

universe v u

/-!
# Monoidal.Coherence.Triangle (Mac Lane's Triangular Unit Coherence Axiom)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §1, p. 163, Equation 7):
The triangle condition reconciles the associator with the left and right unitors:
```text
    a ⊗ (e ⊗ c) ───────── α ─────────> (a ⊗ e) ⊗ c
          │                                   │
          │ 1 ⊗ λ                             │ ρ ⊗ 1
          v                                   v
        a ⊗ c ─────────────────────────────> a ⊗ c
```
In diagrammatic composition order ($f \gg g$):
$$(1_a \otimes \lambda_c) = \alpha_{a, e, c} \gg (\rho_a \otimes 1_c)$$
or equivalently:
$$\alpha_{a, e, c} \gg (\rho_a \otimes 1_c) = (1_a \otimes \lambda_c)$$

This condition ensures that inserting a unit object $e$ into the middle of a product
and deleting it via $\lambda$ is coherent with reassociating and deleting it via $\rho$.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Mac Lane's Triangular Unit Coherence Axiom (CWM VII.1.7). -/
class HasTriangle (B : Type u) [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B]
    [HasTensor.{v} B] [HasAssociator.{v} B] [HasUnitors.{v} B] : Prop where
  triangle : ∀ (a c : B),
    (HasAssociator.associator a 𝟙_M c).hom ≫
    ((HasUnitors.rightUnitor a).hom ⊗_hom 𝟙 c) =
    (𝟙 a ⊗_hom (HasUnitors.leftUnitor c).hom)

end Monoidal.Coherence
