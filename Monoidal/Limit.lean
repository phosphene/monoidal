import Monoidal.Limit.Filtered
import Monoidal.Limit.Dinatural
import Monoidal.Limit.Wedge
import Monoidal.Limit.End
import Monoidal.Limit.Coend

/-!
# Monoidal.Limit (Mac Lane Chapter IX Special Limits)

This module gathers the formalizations of Saunders Mac Lane (1971 CWM Chapter IX):
- `Monoidal.Limit.Filtered`: Filtered categories, upper bounds, and coequalizing arrows.
- `Monoidal.Limit.Dinatural`: Dinatural transformations `S ⇛ T` and the commutativity hexagon.
- `Monoidal.Limit.Wedge`: Ending wedges and starting cowedges.
- `Monoidal.Limit.End`: Ends `∫_c S(c, c)` as universal ending wedges, uniqueness up to unique isomorphism.
- `Monoidal.Limit.Coend`: Coends `∫^c S(c, c)` as universal starting cowedges, uniqueness up to unique isomorphism.
-/
