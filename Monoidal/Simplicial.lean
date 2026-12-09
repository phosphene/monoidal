import Monoidal.Simplicial.Basic
import Monoidal.Simplicial.Operators
import Monoidal.Simplicial.Identities
import Monoidal.Simplicial.Commutation
import Monoidal.Simplicial.Addition
import Monoidal.Simplicial.Monoidal
import Monoidal.Simplicial.UniversalMonoid

/-!
# Monoidal.Simplicial (Mac Lane Chapter VII §5 Simplicial Category Δ)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §5 ("The Simplicial Category"):
  Formalization of the augmented simplicial category $\Delta$, coface ($\delta_i$) and
  codegeneracy ($\sigma_i$) operators, cosimplicial identities, ordinal addition $+ : \Delta \times \Delta \to \Delta$,
  and the universal monoid $\mathbf{1} = \langle 1, \mu : 2 \to 1, \eta : 0 \to 1 \rangle$.

## Module Layout
- `Basic`: Finite ordinals as `Nat`, monotone maps `SimplicialHom`, and the category $\Delta$.
- `Operators`: Coface `delta n i` and codegeneracy `sigma n i` operators.
- `Identities`: Coface-coface identity `delta_comp_delta`.
- `Commutation`: Codegeneracy-coface identities `delta_sigma_same` and `delta_sigma_succ`.
- `Addition`: Ordinal addition of morphisms `addHom`.
- `Monoidal`: Bifunctor `addBifunctor` and `HasTensor Nat`.
- `UniversalMonoid`: The universal monoid object $\mathbf{1}$ in $\Delta$.
-/
