import Monoidal.InternalMonoid.Basic
import Monoidal.InternalMonoid.Morphism
import Monoidal.InternalMonoid.Category

/-!
# Monoidal.InternalMonoid (Mac Lane Chapter VII §3 Monoids in a Category)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §3:
  Theory of monoids internal to an arbitrary monoidal category $\langle \mathcal{B}, \otimes, e, \alpha, \lambda, \rho \rangle$.

## Module Layout
- `Basic`: The `MonoidIn B` structure carrying $\langle M, \mu, \eta \rangle$, the associativity diagram (1),
  and the unit diagrams (2).
- `Morphism`: `MonoidHom` morphisms preserving multiplication and unit, with identity and composition proofs.
- `Category`: The category $\mathbf{Mon}_{\mathcal{B}}$ of internal monoids and the forgetful functor $U : \mathbf{Mon}_{\mathcal{B}} \⥤ \mathcal{B}$.
-/
