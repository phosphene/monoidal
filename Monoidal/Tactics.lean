import Monoidal.Tactics.Core
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor
import Monoidal.Tactics.Simplicial

/-!
# Monoidal.Tactics (Root Facade for Strictly Scoped Phosphene Micro-Tactics)

All tactics are `scoped` under `Monoidal.Tactics.{Category,Tensor,Simplicial}` so
importing `Monoidal` adds zero global rules to Lean's Pratt parser tables.
-/
