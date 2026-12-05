import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor

universe v u

/-!
# Monoidal.Coherence.Unitors (Mac Lane Left and Right Unitors)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §1, p. 162, Equation 6):
The monoidal unit object $e$ acts as a left and right identity up to natural isomorphisms:
$$\lambda_a : e \otimes a \xrightarrow{\sim} a, \qquad \rho_a : a \otimes e \xrightarrow{\sim} a$$

Naturality asserts that for any arrow $f : a \to a'$:
$$(1_e \otimes f) \gg \lambda_{a'} = \lambda_a \gg f$$
$$(f \otimes 1_e) \gg \rho_{a'} = \rho_a \gg f$$
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Left and right unitor natural isomorphisms for the monoidal unit object. -/
class HasUnitors (B : Type u) [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B] where
  leftUnitor (a : B) : Iso B (𝟙_M ⊗ a) a
  rightUnitor (a : B) : Iso B (a ⊗ 𝟙_M) a
  left_naturality : ∀ {a a' : B} (f : a ⟶ a'),
    (𝟙 𝟙_M ⊗_hom f) ≫ (leftUnitor a').hom = (leftUnitor a).hom ≫ f
  right_naturality : ∀ {a a' : B} (f : a ⟶ a'),
    (f ⊗_hom 𝟙 𝟙_M) ≫ (rightUnitor a').hom = (rightUnitor a).hom ≫ f

end Monoidal.Coherence
