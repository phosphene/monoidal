import Monoidal.Ground.Ordinal.OrdMap

/-!
# Monoidal.Tactics.Simplicial (Scoped Ordinal Map Extensionality Tactic)

Deterministic normalizer for `OrdMap` equality goals via extensionality and `Fin.ext`.
-/

namespace Monoidal.Tactics.Simplicial

/-- Reduces an `OrdMap` equality goal to pointwise `Nat` index equality on `Fin`. -/
scoped macro "ord_map_ext" : tactic =>
  `(tactic| (
    apply Monoidal.Ground.Ordinal.OrdMap.ext
    intro _
    apply Fin.ext
    simp only [Monoidal.Ground.Ordinal.OrdMap.comp, Monoidal.Ground.Ordinal.OrdMap.id]
  ))

end Monoidal.Tactics.Simplicial
