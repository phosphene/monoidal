import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence
import Monoidal.Preorder.Thin
import Monoidal.Preorder.OrderedMonoid

universe u

/-!
# Monoidal.Preorder.MonoidalCategory (Monoidal Category Instance for Ordered Monoids)

## Mathematical Role
Constructs associators, unitors, pentagon, triangle, and the final `MonoidalCategory`
instance for thin categories derived from ordered monoids.
-/

namespace Monoidal

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

instance (P : Type u) [OrderedMonoid P] : HasAssociator.{0, u} P where
  associator a b c := {
    hom := ThinHom.mk (by
      show OrderedMonoid.mul a (OrderedMonoid.mul b c) ≤ OrderedMonoid.mul (OrderedMonoid.mul a b) c
      rw [← OrderedMonoid.mul_assoc]
      exact Preorder.le_refl _)
    inv := ThinHom.mk (by
      show OrderedMonoid.mul (OrderedMonoid.mul a b) c ≤ OrderedMonoid.mul a (OrderedMonoid.mul b c)
      rw [OrderedMonoid.mul_assoc]
      exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  naturality _ _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasUnitors.{0, u} P where
  leftUnitor a := {
    hom := ThinHom.mk (by
      show OrderedMonoid.mul OrderedMonoid.one a ≤ a
      rw [OrderedMonoid.one_mul]
      exact Preorder.le_refl _)
    inv := ThinHom.mk (by
      show a ≤ OrderedMonoid.mul OrderedMonoid.one a
      rw [OrderedMonoid.one_mul]
      exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  rightUnitor a := {
    hom := ThinHom.mk (by
      show OrderedMonoid.mul a OrderedMonoid.one ≤ a
      rw [OrderedMonoid.mul_one]
      exact Preorder.le_refl _)
    inv := ThinHom.mk (by
      show a ≤ OrderedMonoid.mul a OrderedMonoid.one
      rw [OrderedMonoid.mul_one]
      exact Preorder.le_refl _)
    hom_inv_id := ThinHom.subsingleton _ _ _ _
    inv_hom_id := ThinHom.subsingleton _ _ _ _
  }
  left_naturality _ := ThinHom.subsingleton _ _ _ _
  right_naturality _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasPentagon.{0, u} P where
  pentagon _ _ _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasTriangle.{0, u} P where
  triangle _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : MonoidalCategory.{0, u} P where

end Monoidal
