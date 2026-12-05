import Monoidal.Action.Basic
import Monoidal.Action.Morphism

/-!
# Monoidal.Action (Mac Lane Chapter VII §4 Actions and Module Objects)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §4:
  Generalization of monoid actions and representations to module objects in an arbitrary
  monoidal category $\langle \mathcal{B}, \otimes, e, \alpha, \lambda, \rho \rangle$.

## Module Layout
- `Basic`: `LeftAction M` and `RightAction M` structures carrying action morphism $\nu : M \otimes A \to A$,
  action associativity diagram, unit diagram, and regular representations `leftRegular`, `rightRegular`.
- `Morphism`: Equivariant morphisms `LeftActionHom`, composition, identity, and the category $M\text{-}\mathbf{LAct}$
  with forgetful functor $U : M\text{-}\mathbf{LAct} \⥤ \mathcal{B}$.
-/
