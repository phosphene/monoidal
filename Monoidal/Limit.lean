import Monoidal.Limit.Filtered
import Monoidal.Limit.Dinatural
import Monoidal.Limit.Wedge
import Monoidal.Limit.End
import Monoidal.Limit.Coend
import Monoidal.Limit.NaturalTransformationEnd
import Monoidal.Limit.Fubini

/-!
# Monoidal.Limit (Mac Lane Chapter IX Special Limits)

This module gathers the complete formalizations of Saunders Mac Lane (1971 CWM Chapter IX):
- `Monoidal.Limit.Filtered`: Filtered categories, upper bounds, and coequalizing arrows (IX.1–2).
- `Monoidal.Limit.Dinatural`: Dinatural transformations `S ⇛ T` and the commutativity hexagon (IX.4).
- `Monoidal.Limit.Wedge`: Ending wedges and starting cowedges (IX.5–6).
- `Monoidal.Limit.End`: Ends `∫_c S(c, c)` as universal ending wedges, uniqueness up to unique isomorphism (IX.5).
- `Monoidal.Limit.Coend`: Coends `∫^c S(c, c)` as universal starting cowedges, uniqueness up to unique isomorphism (IX.6).
- `Monoidal.Limit.NaturalTransformationEnd`: Functorial action of ends on natural transformations (IX.7).
- `Monoidal.Limit.Fubini`: Double ends and the categorical Fubini isomorphism (IX.8).
-/
