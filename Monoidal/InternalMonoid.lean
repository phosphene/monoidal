import Monoidal.InternalMonoid.Basic
import Monoidal.InternalMonoid.Morphism
import Monoidal.InternalMonoid.Category
import Monoidal.InternalMonoid.Forget

/-!
# Monoidal.InternalMonoid (Mac Lane Chapter VII §3 Internal Monoids in a Monoidal Category)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §3 ("Monoids"):
  Formalization of an internal monoid $\langle M, \mu : M \otimes M \to M, \eta : e \to M \rangle$,
  monoid homomorphisms $f : M \to M'$, the category $\mathbf{Mon}_{\mathcal{B}}$, and the forgetful functor
  $U : \mathbf{Mon}_{\mathcal{B}} \to \mathcal{B}$.

## Module Layout
- `Basic`: Definition of `MonoidIn B` with associativity and left/right unit diagrams.
- `Morphism`: Definition of `MonoidHom M M'` preserving multiplication and unit.
- `Category`: Category instance on `MonoidIn B`.
- `Forget`: Canonical forgetful functor `forget B : MonoidIn B ⥤ B`.
-/
