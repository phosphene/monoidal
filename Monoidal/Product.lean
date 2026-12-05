import Monoidal.Product.Basic
import Monoidal.Product.Bifunctor

/-!
# Monoidal.Product (Categorical Products and Bifunctors)

## Conceptual Genealogy
- **Eilenberg & Mac Lane (1945)**, *General Theory of Natural Equivalences* (§2):
  Construction of product categories $C \times D$ with pair objects and pair morphisms.
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician* (Chapter II, §3):
  Theory of bifunctors $B : C \times D \⥤ E$, partial functors $B(-, Y)$ and $B(X, -)$,
  and Mac Lane's factorization theorem:
  $$B(f, g) = B(f, \mathbb{1}) \gg B(\mathbb{1}, g) = B(\mathbb{1}, g) \gg B(f, \mathbb{1})$$

## Module Layout
- `Basic`: Product category structure on primitives (Quiver, HasId, HasComp, IsAssociative, IsUnital, Category)
  and canonical projection functors `fstFunctor` and `sndFunctor`.
- `Bifunctor`: Bifunctors `(C × D) ⥤ E`, partial evaluation functors `fixFirst` and `fixSecond`,
  and Mac Lane's factorization theorems.
-/
