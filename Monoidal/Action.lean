import Monoidal.Action.Basic
import Monoidal.Action.Regular
import Monoidal.Action.Morphism
import Monoidal.Action.Category

/-!
# Monoidal.Action (Mac Lane Chapter VII §4 Actions and Modules in a Category)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §4 ("Actions"):
  Formalization of actions of monoids in a monoidal category, module objects,
  equivariant action morphisms, the category $M\text{-}\mathbf{LAct}$,
  and regular representations.

## Module Layout
- `Basic`: Definition of `LeftAction` and `RightAction`.
- `Regular`: Left and right regular representations (`leftRegular`, `rightRegular`).
- `Morphism`: Equivariant homomorphisms `LeftActionHom` between actions.
- `Category`: Category instance on `LeftAction M` and forgetful functor `forget M`.
-/
