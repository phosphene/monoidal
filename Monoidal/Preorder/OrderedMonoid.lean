import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Preorder.Thin

universe u

/-!
# Monoidal.Preorder.OrderedMonoid (Ordered Monoids & Tensor Structure)

## Mathematical Role
Ordered monoids package preorders equipped with a compatible monoidal multiplication.
-/

namespace Monoidal

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Ordered monoid as a strict monoidal thin category. -/
class OrderedMonoid (P : Type u) extends Preorder P where
  mul : P → P → P
  one : P
  mul_le_mul : ∀ {w x y z : P}, w ≤ x → y ≤ z → mul w y ≤ mul x z
  one_mul : ∀ x : P, mul one x = x
  mul_one : ∀ x : P, mul x one = x
  mul_assoc : ∀ x y z : P, mul (mul x y) z = mul x (mul y z)

def orderedMonoidTensor (P : Type u) [OrderedMonoid P] : (P × P) ⥤ P where
  obj p := OrderedMonoid.mul p.1 p.2
  map {_ _} f := ThinHom.mk (OrderedMonoid.mul_le_mul f.fst.leVal f.snd.leVal)
  map_id _ := ThinHom.subsingleton _ _ _ _
  map_comp _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasTensor.{0, u} P where
  tensor := orderedMonoidTensor P
  unit := OrderedMonoid.one

theorem orderedMonoid_tensorObj_def (P : Type u) [OrderedMonoid P] (X Y : P) :
    X ⊗ Y = OrderedMonoid.mul X Y := rfl

end Monoidal
