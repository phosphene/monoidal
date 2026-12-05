import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle

universe v u

/-!
# Monoidal.Coherence.Basic (Full Monoidal Category Structure)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter VII.1.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Full Monoidal Category structure according to Mac Lane CWM VII.1. -/
class MonoidalCategory (B : Type u) extends
  Category.{v} B,
  HasTensor.{v} B,
  HasAssociator.{v} B,
  HasUnitors.{v} B,
  HasPentagon.{v} B,
  HasTriangle.{v} B

end Monoidal.Coherence
