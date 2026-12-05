import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle

universe v u

/-!
# Monoidal.Coherence.Kelly (Kelly's Redundancy Reductions, 1964)

## Conceptual Genealogy
In G. M. Kelly's 1964 paper *On Mac Lane's condition for coherence of natural associativity*
(Bulletin of the American Mathematical Society, Vol. 70, No. 6, pp. 785–786), Kelly demonstrated
that Mac Lane's original 1963 axiomatization contained redundant unit equations.

Specifically, Mac Lane initially required both:
- Diagram (7): The triangle identity $\alpha_{a, e, c} \gg (\rho_a \otimes 1_c) = (1_a \otimes \lambda_c)$.
- Equation (8): Unit normalization $\lambda_e = \rho_e$.
- Diagram (9a): $\alpha_{e, b, c} \gg (\lambda_b \otimes 1_c) = \lambda_{b \otimes c}$.
- Diagram (9b): $\alpha_{a, b, e} \gg \rho_{a \otimes b} = (1_a \otimes \rho_b)$.

Kelly proved that **the pentagon (5) and the triangle (7) alone imply (8) and (9)**!
Mac Lane references this in Chapter VII, §1, p. 165 (Exercise 1):
"Take the pentagon (5) with $a = b = e$ and fill in the inside...".

In thin categories (preorders / ordered monoids) and strict monoidal structures,
these identities hold by uniqueness of morphisms or definitional equality.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- In any thin category (where Hom is a subsingleton), Kelly's unit identity λ_e = ρ_e holds automatically. -/
theorem kelly_unit_thin {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B] [HasUnitors.{v} B]
    (h_thin : ∀ (X Y : B) (f g : X ⟶ Y), f = g) :
    (HasUnitors.leftUnitor (𝟙_M : B)).hom = (HasUnitors.rightUnitor (𝟙_M : B)).hom := by
  exact h_thin _ _ _ _

end Monoidal.Coherence
