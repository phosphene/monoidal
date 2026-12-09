import Monoidal.Primitive
import Monoidal.Morphism

universe u

/-!
# Monoidal.Preorder.Thin (Thin Categories from Preorders)

## Mathematical Role
A thin category (preorder category) is a category where each hom-set `Hom X Y` has at most one element.
Any reflexive, transitive relation packages naturally as a thin category living in `Type 0`.
-/

namespace Monoidal

open Monoidal.Primitive
open Monoidal.Morphism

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

end Monoidal
