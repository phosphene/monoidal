import Monoidal.Product.Basic
import Monoidal.Product.Projections
import Monoidal.Product.Bifunctor
import Monoidal.Product.Factorization

/-!
# Monoidal.Product (Root Facade for Product Categories & Bifunctors)

## Conceptual Genealogy
Saunders Mac Lane (1971, *Categories for the Working Mathematician*, Chapter II, §3).
Product categories and functors of two variables.

Re-exports decomposed Product micro-modules:
- `Monoidal.Product.Basic`: `ProdHom`, product category instance.
- `Monoidal.Product.Projections`: `fstFunctor`, `sndFunctor`.
- `Monoidal.Product.Bifunctor`: `Bifunctor`, `fixSecond`, `fixFirst`.
- `Monoidal.Product.Factorization`: `bifunctor_factorization`, `bifunctor_factorization_alt`.
-/
