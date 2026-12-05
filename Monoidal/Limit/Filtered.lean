import Monoidal.Primitive
import Monoidal.Category

universe v u

/-!
# Monoidal.Limit.Filtered (Filtered Categories & Filtered Limits)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter IX.1 ("Filtered Limits", pp. 211–214).

## Definition & Intuition
A category `J` is filtered if it is non-empty and satisfies:
1. (Cone over discrete 2-object diagrams): For any two objects `j, j' : J`, there exists an object `k : J`
   and arrows `u : j ⟶ k`, `v : j' ⟶ k`.
2. (Cone over parallel arrows): For any two parallel arrows `u, v : i ⟶ j`, there exists an object `k : J`
   and an arrow `w : j ⟶ k` such that `u ≫ w = v ≫ w` (coequalizing pair).

Filtered categories generalize directed posets and ensure that finite limits commute with filtered colimits
in canonical algebraic categories such as `Set`, `Ab`, and `Mod_R`.
-/

namespace Monoidal.Limit

open Monoidal.Primitive

/-- Mac Lane condition (a): Common upper target for any two objects. -/
class HasUpperBounds (J : Type u) [Quiver.{v} J] where
  bound (j j' : J) : J
  toBoundLeft (j j' : J) : j ⟶ bound j j'
  toBoundRight (j j' : J) : j' ⟶ bound j j'

/-- Mac Lane condition (b): Common equalizer arrow for any parallel pair of arrows. -/
class HasCoequalizingArrows (J : Type u) [Quiver.{v} J] [HasComp.{v} J] where
  coequalizerTarget {i j : J} (u v : i ⟶ j) : J
  coequalizingArrow {i j : J} (u v : i ⟶ j) : j ⟶ coequalizerTarget u v
  coequalize {i j : J} (u v : i ⟶ j) :
    u ≫ coequalizingArrow u v = v ≫ coequalizingArrow u v

/-- A category J is filtered according to Mac Lane CWM IX.1. -/
class IsFiltered (J : Type u) [Quiver.{v} J] [HasId.{v} J] [HasComp.{v} J] [Category.{v} J] extends
  HasUpperBounds J,
  HasCoequalizingArrows J where
  nonempty_obj : Nonempty J

end Monoidal.Limit
