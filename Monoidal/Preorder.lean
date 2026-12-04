import Monoidal.Category

universe u

/-!
# Monoidal.Preorder (Thin Categories & Monoidal Preorders)

## Mathematical Role
A thin category (preorder category) is a category where each hom-set `Hom X Y` has at most one element.
Monoidal preorders form the strict algebraic backbone of:
- Enriched category theory over truth-values ($V = \mathbf{2}$) or quantales ($V = Q$).
- Resource calculi, linear logic, and order-theoretic tensor relations.
-/

namespace Monoidal

/-- NL: Preorder specification (reflexive, transitive relation). -/
class Preorder (P : Type u) extends LE P where
  le_refl (x : P) : x ≤ x
  le_trans {x y z : P} : x ≤ y → y ≤ z → x ≤ z

/-- NL: Preorder structure packaged as a thin category hom living in `Type 0`. -/
inductive ThinHom (P : Type u) [LE P] (X Y : P) : Type 0 where
  | mk (le : X ≤ Y) : ThinHom P X Y

theorem ThinHom.leVal {P : Type u} [LE P] {X Y : P} : ThinHom P X Y → X ≤ Y
  | .mk h => h

theorem ThinHom.subsingleton {P : Type u} [LE P] (X Y : P) (f g : ThinHom P X Y) : f = g := by
  cases f; cases g; rfl

instance ThinCategory (P : Type u) [Preorder P] : Category P where
  Hom X Y := ThinHom P X Y
  id X := ThinHom.mk (Preorder.le_refl X)
  comp f g := ThinHom.mk (Preorder.le_trans f.leVal g.leVal)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- NL: Ordered monoid as a strict monoidal thin category. -/
class OrderedMonoid (P : Type u) extends Preorder P where
  mul : P → P → P
  one : P
  mul_le_mul : ∀ {w x y z : P}, w ≤ x → y ≤ z → mul w y ≤ mul x z
  one_mul : ∀ x : P, mul one x = x
  mul_one : ∀ x : P, mul x one = x
  mul_assoc : ∀ x y z : P, mul (mul x y) z = mul x (mul y z)

instance (P : Type u) [OrderedMonoid P] : MonoidalCategory P where
  tensorObj x y := OrderedMonoid.mul x y
  unitObj := OrderedMonoid.one
  tensorHom f g := ThinHom.mk (OrderedMonoid.mul_le_mul f.leVal g.leVal)
  tensor_id X Y := ThinHom.subsingleton _ _ _ _
  tensor_comp f₁ g₁ f₂ g₂ := ThinHom.subsingleton _ _ _ _
  associator X Y Z := {
    hom := ThinHom.mk (by rw [OrderedMonoid.mul_assoc]; exact Preorder.le_refl _)
    inv := ThinHom.mk (by rw [← OrderedMonoid.mul_assoc]; exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  leftUnitor X := {
    hom := ThinHom.mk (by rw [OrderedMonoid.one_mul]; exact Preorder.le_refl _)
    inv := ThinHom.mk (by rw [OrderedMonoid.one_mul]; exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  rightUnitor X := {
    hom := ThinHom.mk (by rw [OrderedMonoid.mul_one]; exact Preorder.le_refl _)
    inv := ThinHom.mk (by rw [OrderedMonoid.mul_one]; exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  pentagon W X Y Z := ThinHom.subsingleton _ _ _ _
  triangle X Y := ThinHom.subsingleton _ _ _ _

end Monoidal
