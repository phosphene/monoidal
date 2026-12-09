import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.InternalMonoid

universe v u

/-!
# Monoidal.Action.Basic (Actions of Internal Monoids / Modules in a Category)

## Conceptual Genealogy
Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §4,
"Actions", pp. 174–175). Left and right actions of an internal monoid $M$ on an object $A$.
-/

namespace Monoidal.Action

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- A left action $\nu : M \otimes A \to A$ of an internal monoid $M$ on an object $A$. -/
structure LeftAction {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) where
  carrier : B
  act : (M.carrier ⊗ carrier) ⟶ carrier
  assoc : (HasAssociator.associator M.carrier M.carrier carrier).hom ≫
    (M.mul ⊗_hom 𝟙 carrier) ≫ act =
    (𝟙 M.carrier ⊗_hom act) ≫ act
  unit : (M.unit ⊗_hom 𝟙 carrier) ≫ act = (HasUnitors.leftUnitor carrier).hom

/-- A right action $\sigma : A \otimes M \to A$ of an internal monoid $M$ on an object $A$. -/
structure RightAction {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) where
  carrier : B
  act : (carrier ⊗ M.carrier) ⟶ carrier
  assoc : (HasAssociator.associator carrier M.carrier M.carrier).hom ≫
    (act ⊗_hom 𝟙 M.carrier) ≫ act =
    (𝟙 carrier ⊗_hom M.mul) ≫ act
  unit : (𝟙 carrier ⊗_hom M.unit) ≫ act = (HasUnitors.rightUnitor carrier).hom

end Monoidal.Action
