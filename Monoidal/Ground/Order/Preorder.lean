universe u

/-!
# Monoidal.Ground.Order.Preorder (Tier I Autonomous Preorder)

Zero category imports. Pure reflexive, transitive binary relations.
-/

namespace Monoidal.Ground.Order

/-- Preorder specification (reflexive, transitive relation). -/
class Preorder (P : Type u) extends LE P where
  le_refl (x : P) : x ≤ x
  le_trans {x y z : P} : x ≤ y → y ≤ z → x ≤ z

instance : Preorder Nat where
  le_refl := Nat.le_refl
  le_trans := @Nat.le_trans

end Monoidal.Ground.Order
