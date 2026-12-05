import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.InternalMonoid
import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators
import Monoidal.Simplicial.Identities
import Monoidal.Simplicial.Monoidal

universe v u

/-!
# Monoidal.Simplicial.UniversalMonoid (The Universal Monoid 1 in Δ)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §5, p. 175):
"Since $1$ is terminal in $\Delta$, there are unique arrows:
$$\mu : 2 \to 1 \quad (\sigma_0 : 2 \to 1)$$
$$\eta : 0 \to 1 \quad (\delta_0 : 0 \to 1)$$
For the same reason, these arrows form a monoid $\langle 1, \mu, \eta \rangle$ in $\Delta$.
It is 'universal' in the following sense:
Given any monoid $\langle c, \mu', \eta' \rangle$ in a strict monoidal category $\langle \mathcal{B}, \otimes, e \rangle$,
there is a unique strict monoidal functor $F : \langle \Delta, +, 0 \rangle \to \langle \mathcal{B}, \otimes, e \rangle$
such that $F(1) = c, F(\mu) = \mu', F(\eta) = \eta'$."
-/

namespace Monoidal.Simplicial

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- The unique multiplication arrow μ : 2 → 1 in Δ, given by σ_0 (Mac Lane CWM VII.5, p. 175). -/
def universalMul : SimplicialHom 2 1 := sigma 1 ⟨0, by omega⟩

/-- The unique unit arrow η : 0 → 1 in Δ, given by δ_0 (Mac Lane CWM VII.5, p. 175). -/
def universalUnit : SimplicialHom 0 1 := delta 0 ⟨0, by omega⟩

/-- Any two arrows into terminal object 1 in Δ are equal. -/
theorem hom_to_one_unique {n : Nat} (f g : SimplicialHom n 1) : f = g := by
  apply SimplicialHom.ext
  intro k
  ext
  have : (f.toFun k).val = 0 := by
    have := (f.toFun k).isLt
    omega
  have hg : (g.toFun k).val = 0 := by
    have := (g.toFun k).isLt
    omega
  omega

/-- Associativity of universal multiplication: any two parallel arrows 3 → 1 are equal. -/
theorem universal_mul_assoc (f g : SimplicialHom 3 1) : f = g :=
  hom_to_one_unique f g

/-- Left and right unit laws: any two parallel arrows into 1 are equal. -/
theorem universal_unit_law (f g : SimplicialHom 1 1) : f = g :=
  hom_to_one_unique f g

end Monoidal.Simplicial
