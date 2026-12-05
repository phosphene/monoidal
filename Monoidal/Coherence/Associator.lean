import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor

universe v u

/-!
# Monoidal.Coherence.Associator (Mac Lane Associator Natural Isomorphism)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §1, p. 162, Equation 4):
An associator is a natural isomorphism between the two iterated tensor products:
$$\alpha = \alpha_{a,b,c} : a \otimes (b \otimes c) \xrightarrow{\sim} (a \otimes b) \otimes c$$

### Directional Convention Note
Notice that Mac Lane defines $\alpha$ mapping from **right-associated** $a \otimes (b \otimes c)$
to **left-associated** $(a \otimes b) \otimes c$. (Some modern texts reverse this convention;
we adhere strictly to Mac Lane's canonical direction).

Naturality of $\alpha$ asserts that for all arrows $f : a \to a'$, $g : b \to b'$, $h : c \to c'$:
$$(f \otimes (g \otimes h)) \gg \alpha_{a',b',c'} = \alpha_{a,b,c} \gg ((f \otimes g) \otimes h)$$
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- The associator natural isomorphism: for every triple of objects `(a, b, c)`,
an isomorphism `α a b c : a ⊗ (b ⊗ c) ≅ (a ⊗ b) ⊗ c` commuting with morphism tensors. -/
class HasAssociator (B : Type u) [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B] where
  associator (a b c : B) : Iso B (a ⊗ (b ⊗ c)) ((a ⊗ b) ⊗ c)
  naturality : ∀ {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c'),
    (f ⊗_hom (g ⊗_hom h)) ≫ (associator a' b' c').hom =
    (associator a b c).hom ≫ ((f ⊗_hom g) ⊗_hom h)

end Monoidal.Coherence
