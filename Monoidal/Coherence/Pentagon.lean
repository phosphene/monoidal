import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator

universe v u

/-!
# Monoidal.Coherence.Pentagon (Mac Lane's Pentagonal Coherence Axiom)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §1, p. 162, Equation 5):
The pentagon condition ensures that all reassociations of a four-fold tensor product coincide:
```text
  a ⊗ (b ⊗ (c ⊗ d)) ───────── α ─────────> (a ⊗ b) ⊗ (c ⊗ d) ───────── α ─────────> ((a ⊗ b) ⊗ c) ⊗ d
          │                                                                                 ^
          │ 1 ⊗ α                                                                           │ α ⊗ 1
          v                                                                                 │
  a ⊗ ((b ⊗ c) ⊗ d) ─────────────────────── α ───────────────────────> (a ⊗ (b ⊗ c)) ⊗ d ───┘
```
In diagrammatic composition order ($f \gg g$):
$$\alpha_{a, b, c \otimes d} \gg \alpha_{a \otimes b, c, d} =
  (1_a \otimes \alpha_{b, c, d}) \gg \alpha_{a, b \otimes c, d} \gg (\alpha_{a, b, c} \otimes 1_d)$$

Mac Lane (and Stasheff 1963 in the topological context of $A_\infty$-spaces) proved that
this single 5-cycle identity is the necessary and sufficient condition to guarantee that
*all* formal diagrams of associators on $n$-fold products commute (the Coherence Theorem).
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Mac Lane's Pentagonal Coherence Axiom (CWM VII.1.5). -/
class HasPentagon (B : Type u) [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B]
    [HasTensor.{v} B] [HasAssociator.{v} B] : Prop where
  pentagon : ∀ (a b c d : B),
    (HasAssociator.associator a b (c ⊗ d)).hom ≫
    (HasAssociator.associator (a ⊗ b) c d).hom =
    (𝟙 a ⊗_hom (HasAssociator.associator b c d).hom) ≫
    (HasAssociator.associator a (b ⊗ c) d).hom ≫
    ((HasAssociator.associator a b c).hom ⊗_hom 𝟙 d)

end Monoidal.Coherence
