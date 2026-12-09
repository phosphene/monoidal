import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Basic
import Monoidal.InternalMonoid.Basic
import Monoidal.InternalMonoid.Category

universe v u

/-!
# Monoidal.InternalMonoid.Forget (Forgetful Functor from Mon_B to B)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter VII, §3, p. 171).
The canonical forgetful functor $U : \mathbf{Mon}_{\mathcal{B}} \to \mathcal{B}$.
-/

namespace Monoidal.InternalMonoid

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Coherence

/-- The canonical forgetful functor U : Mon_B ⥤ B extracting the underlying carrier object. -/
def forget (B : Type u) [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] : (MonoidIn B) ⥤ B where
  obj M := M.carrier
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

end Monoidal.InternalMonoid
