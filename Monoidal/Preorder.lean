import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence

universe u

/-!
# Monoidal.Preorder (Thin Categories & Monoidal Preorders)

## Mathematical Role
A thin category (preorder category) is a category where each hom-set `Hom X Y` has at most one element.
Monoidal preorders form the strict algebraic backbone of:
- Enriched category theory over truth-values ($V = \mathbf{2}$) or quantales ($V = Q$).
- Resource calculi, linear logic, and order-theoretic tensor relations.

## Decomposed Architecture
Under Phosphene DFT, this module synthesizes thin categories and ordered monoids directly
from the atomic categorical primitives (`Quiver`, `HasId`, `HasComp`, `IsAssociative`, `IsUnital`)
and monoidal coherence layers (`HasTensor`, `HasAssociator`, `HasUnitors`, `HasPentagon`, `HasTriangle`).
-/

namespace Monoidal

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Preorder specification (reflexive, transitive relation). -/
class Preorder (P : Type u) extends LE P where
  le_refl (x : P) : x ≤ x
  le_trans {x y z : P} : x ≤ y → y ≤ z → x ≤ z

/-- Preorder structure packaged as a thin category hom living in `Type 0`. -/
inductive ThinHom (P : Type u) [LE P] (X Y : P) : Type 0 where
  | mk (le : X ≤ Y) : ThinHom P X Y

theorem ThinHom.leVal {P : Type u} [LE P] {X Y : P} : ThinHom P X Y → X ≤ Y
  | .mk h => h

theorem ThinHom.subsingleton {P : Type u} [LE P] (X Y : P) (f g : ThinHom P X Y) : f = g := by
  cases f; cases g; rfl

instance (P : Type u) [LE P] : Quiver.{0, u} P where
  Hom X Y := ThinHom P X Y

instance (P : Type u) [Preorder P] : HasId.{0, u} P where
  id X := ThinHom.mk (Preorder.le_refl X)

instance (P : Type u) [Preorder P] : HasComp.{0, u} P where
  comp f g := ThinHom.mk (Preorder.le_trans f.leVal g.leVal)

instance (P : Type u) [Preorder P] : IsAssociative.{0, u} P where
  assoc _ _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [Preorder P] : IsLeftUnital.{0, u} P where
  id_comp _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [Preorder P] : IsRightUnital.{0, u} P where
  comp_id _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [Preorder P] : IsUnital.{0, u} P where

instance ThinCategory (P : Type u) [Preorder P] : Category.{0, u} P where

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
