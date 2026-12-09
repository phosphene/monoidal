import Monoidal.Ground
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Action
import Monoidal.Category
import Monoidal.Limit
import Monoidal.Meta
import Monoidal.Tactics
import Monoidal.Model
import Monoidal.Return

/-!
# Monoidal (Root Library Facade)

100% standalone, 100% computable, 100% `scoped`-syntax formalization of Mac Lane's
Monoidal Category Theory (Chapters VII, IX, XI) & Kelly's Coherence Reductions:
- Tier I (`Monoidal.Ground`): Autonomous Order, Binary Word, Ordinal/Cosimplicial, and ZMod5/Mat2 algebra (zero category imports).
- Tiers II–V: `Primitive`, `Morphism`, `Functor`, `NatTrans`, `Product`, `Opposite`, `Coherence` (Kelly 1964, Braided/Symmetric + Yang–Baxter, full syntactic Mac Lane Coherence), `InternalMonoid`, `Action`, `Limit` (Ends, Coends, ParamEnd, genuine Fubini).
- Tier VI (`Monoidal.Model`, `Monoidal.Return`): Non-strict `TypeCart`, non-symmetric `BraidedZMod`, non-commutative `Mat2`, `Thin P`, `MonoidalCategory Simplex`, `universalMonoid : MonoidIn Simplex`, bundled `MonoidCat`/`PreorderCat` with `CoeSort`, and `NatTransEnd`.
- Metaprogramming (`Monoidal.Meta`, `Monoidal.Tactics`): Compact `SimpleScopedEnvExtension` registry, opt-in `deriving HomExt`, and deterministic `scoped` micro-tactics.
-/
