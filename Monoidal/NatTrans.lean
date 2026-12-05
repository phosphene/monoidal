import Monoidal.NatTrans.Components
import Monoidal.NatTrans.Naturality
import Monoidal.NatTrans.Vertical
import Monoidal.NatTrans.Horizontal
import Monoidal.NatTrans.Interchange
import Monoidal.NatTrans.Iso

/-!
# Monoidal.NatTrans (Natural Transformations and the Godement 2-Calculus)

## Conceptual Genealogy
- **Eilenberg & Mac Lane (1945)**, *General Theory of Natural Equivalences*:
  Introduction of categories, functors, natural transformations (`F ⟹ G`),
  and natural equivalences (`NatIso`).
- **Roger Godement (1958)**, *Topologie algébrique et théorie des faisceaux*:
  Introduction of horizontal composition (`⊛`), whiskering (`whiskerLeft`, `whiskerRight`),
  and the fundamental Interchange Law relating vertical and horizontal composition.
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*:
  Codification of $\mathbf{Cat}$ as a strict 2-category / bicategory with 0-cells (categories),
  1-cells (functors), and 2-cells (natural transformations).

## Module Layout
- `Components`: Raw object-indexed families of morphisms $\alpha_X : F(X) \to G(X)$.
- `Naturality`: Naturality squares $F(f) \gg \alpha_Y = \alpha_X \gg G(f)$ and `NatTrans` (`⟹`).
- `Vertical`: Pointwise vertical composition ($\alpha \⊟ \beta$).
- `Horizontal`: Horizontal composition ($\alpha \⊛ \beta$) and Godement whiskering.
- `Interchange`: Godement Interchange Theorem: $(\alpha \⊟ \alpha') \⊛ (\beta \⊟ \beta') = (\alpha \⊛ \beta) \⊟ (\alpha' \⊛ \beta')$.
- `Iso`: Natural isomorphisms (`NatIso`) and automatic naturality of component inverses.
-/
