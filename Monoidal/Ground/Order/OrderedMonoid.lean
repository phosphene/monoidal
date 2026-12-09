import Monoidal.Ground.Order.Preorder

universe u

/-!
# Monoidal.Ground.Order.OrderedMonoid (Tier I Autonomous Ordered Monoid)

Zero category imports. Preorders equipped with a monotone, associative binary operation
and two-sided identity.
-/

namespace Monoidal.Ground.Order

/-- An ordered monoid (unbundled Tier I algebraic structure). -/
class OrderedMonoid (P : Type u) extends Preorder P where
  mul : P → P → P
  one : P
  mul_le_mul : ∀ {w x y z : P}, w ≤ x → y ≤ z → mul w y ≤ mul x z
  one_mul : ∀ x : P, mul one x = x
  mul_one : ∀ x : P, mul x one = x
  mul_assoc : ∀ x y z : P, mul (mul x y) z = mul x (mul y z)

instance : OrderedMonoid Nat where
  mul := Nat.add
  one := 0
  mul_le_mul {_ _ _ _} h1 h2 := Nat.add_le_add h1 h2
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

end Monoidal.Ground.Order
