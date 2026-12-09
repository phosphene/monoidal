import Monoidal.NatTrans.Components
import Monoidal.NatTrans.Naturality
import Monoidal.NatTrans.Vertical
import Monoidal.NatTrans.Whiskering
import Monoidal.NatTrans.Horizontal
import Monoidal.NatTrans.Interchange
import Monoidal.NatTrans.Iso

/-!
# Monoidal.NatTrans (Root Facade for Natural Transformations and Godement Calculus)

## Conceptual Genealogy
Samuel Eilenberg & Saunders Mac Lane (1945, *General Theory of Natural Equivalences*, §13).
Roger Godement (1958, *Topologie algébrique et théorie des faisceaux*).
Saunders Mac Lane (1971, *Categories for the Working Mathematician*, Chapter II, §4–5).

Re-exports decomposed NatTrans micro-modules:
- `Monoidal.NatTrans.Components`: Component families between functors.
- `Monoidal.NatTrans.Naturality`: `IsNatural` and full natural transformation type `F ⟹ G`.
- `Monoidal.NatTrans.Vertical`: Vertical composition `vcomp` (`⊟`) and identity transformations.
- `Monoidal.NatTrans.Whiskering`: Left and right whiskering (`whiskerLeft`, `whiskerRight`).
- `Monoidal.NatTrans.Horizontal`: Horizontal composition `hcomp` (`⊛`) and `godement_square`.
- `Monoidal.NatTrans.Interchange`: The Godement Interchange Law.
- `Monoidal.NatTrans.Iso`: Natural isomorphisms `NatIso`.
-/
