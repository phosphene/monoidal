import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.InternalMonoid
import Monoidal.Action.Basic

universe v u

/-!
# Monoidal.Action.Regular (Regular Representations of Internal Monoids)

## Conceptual Genealogy
Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §4, p. 174).
$M$ acts on itself by multiplication $\mu : M \otimes M \to M$.
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- The left regular representation of a monoid M acting on its own carrier by multiplication. -/
def leftRegular {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : LeftAction M where
  carrier := M.carrier
  act := M.mul
  assoc := M.assoc
  unit := M.left_unit

/-- The right regular representation of a monoid M acting on its own carrier by multiplication. -/
def rightRegular {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : RightAction M where
  carrier := M.carrier
  act := M.mul
  assoc := M.assoc
  unit := M.right_unit

end Monoidal.Action
