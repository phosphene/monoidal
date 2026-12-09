import Monoidal.Limit.Filtered
import Monoidal.Limit.Dinatural
import Monoidal.Limit.Wedge
import Monoidal.Limit.CowedgeHom
import Monoidal.Limit.End
import Monoidal.Limit.Coend
import Monoidal.Limit.DoubleEndingWedge
import Monoidal.Limit.ParamEnd
import Monoidal.Limit.FubiniWedges
import Monoidal.Limit.Fubini
import Monoidal.Limit.NaturalTransformationEnd

/-!
# Monoidal.Limit (Mac Lane Chapter IX Special Limits, Ends, and Coends)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter IX ("Special Limits"):
  Filtered categories, filtered limits, dinatural transformations, universal wedges, ends, coends,
  and iterated ends (Fubini isomorphism).

## Module Layout
- `Filtered`: Filtered categories and directed systems.
- `Dinatural`: Dinatural transformations (Mac Lane IX.4).
- `Wedge`: Universal ending wedges and starting cowedges (Mac Lane IX.4).
- `CowedgeHom`: Morphisms of starting cowedges.
- `End`: Ends as universal wedges and uniqueness up to unique isomorphism (Mac Lane IX.5).
- `Coend`: Coends as universal starting cowedges (Mac Lane IX.6).
- `DoubleEndingWedge`: Double ending wedges for functors of two pairs of variables.
- `Fubini`: Double ends and the categorical Fubini isomorphism (Mac Lane IX.8).
- `NaturalTransformationEnd`: The end of Hom(F-, G-) as natural transformations NatTrans(F, G) (Mac Lane IX.5).
-/
