import Monoidal.Ground.Order
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence

universe u

/-!
# Monoidal.Return.ThinCat (Meserve Returnability: Preorders & Ordered Monoids)

1. Wraps a preorder `P` as `Thin P` (avoiding global `[LE P] : Quiver P` collisions!),
   deriving `Category (Thin P)` and `MonoidalCategory (Thin P)` from `OrderedMonoid P`.
2. Packages preorders as single-parameter bundled objects `PreorderCat` with `CoeSort`.
-/

namespace Monoidal.Return

open Monoidal.Ground.Order Monoidal.Primitive Monoidal.Morphism Monoidal.Functor Monoidal.Product Monoidal.Coherence

/-- Explicit wrapper turning a `Preorder P` into a thin category without hijacking raw `P`. -/
structure Thin (P : Type u) where
  val : P
  deriving DecidableEq, Repr

/-- Morphisms in `Thin P` are proof-irrelevant witnesses `X.val ≤ Y.val`. -/
inductive ThinHom (P : Type u) [LE P] (X Y : Thin P) : Type 0 where
  | mk (le : X.val ≤ Y.val) : ThinHom P X Y

theorem ThinHom.leVal {P : Type u} [LE P] {X Y : Thin P} : ThinHom P X Y → X.val ≤ Y.val
  | .mk h => h

theorem ThinHom.subsingleton {P : Type u} [LE P] (X Y : Thin P) (f g : ThinHom P X Y) : f = g := by
  cases f; cases g; rfl

instance (P : Type u) [LE P] : Quiver.{0, u} (Thin P) where Hom := ThinHom P
instance (P : Type u) [Preorder P] : HasId.{0, u} (Thin P) where id X := .mk (Preorder.le_refl X.val)
instance (P : Type u) [Preorder P] : HasComp.{0, u} (Thin P) where
  comp f g := .mk (Preorder.le_trans f.leVal g.leVal)
instance (P : Type u) [Preorder P] : IsAssociative.{0, u} (Thin P) where
  assoc _ _ _ := ThinHom.subsingleton _ _ _ _
instance (P : Type u) [Preorder P] : IsLeftUnital.{0, u} (Thin P) where
  id_comp _ := ThinHom.subsingleton _ _ _ _
instance (P : Type u) [Preorder P] : IsRightUnital.{0, u} (Thin P) where
  comp_id _ := ThinHom.subsingleton _ _ _ _
instance (P : Type u) [Preorder P] : IsUnital.{0, u} (Thin P) where
instance (P : Type u) [Preorder P] : Category.{0, u} (Thin P) where

def thinTensor (P : Type u) [OrderedMonoid P] : (Thin P × Thin P) ⥤ Thin P where
  obj p := ⟨OrderedMonoid.mul p.1.val p.2.val⟩
  map f := .mk (OrderedMonoid.mul_le_mul f.fst.leVal f.snd.leVal)
  map_id _ := ThinHom.subsingleton _ _ _ _
  map_comp _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasTensor.{0, u} (Thin P) where
  tensor := thinTensor P; unit := ⟨OrderedMonoid.one⟩

instance (P : Type u) [OrderedMonoid P] : HasAssociator.{0, u} (Thin P) where
  associator a b c :=
    { hom := .mk (by change OrderedMonoid.mul a.val (OrderedMonoid.mul b.val c.val) ≤ _; rw [← OrderedMonoid.mul_assoc]; exact Preorder.le_refl _)
      inv := .mk (by change OrderedMonoid.mul (OrderedMonoid.mul a.val b.val) c.val ≤ _; rw [OrderedMonoid.mul_assoc]; exact Preorder.le_refl _)
      hom_inv_id := ThinHom.subsingleton _ _ _ _, inv_hom_id := ThinHom.subsingleton _ _ _ _ }
  naturality _ _ _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasUnitors.{0, u} (Thin P) where
  leftUnitor a :=
    { hom := .mk (by change OrderedMonoid.mul OrderedMonoid.one a.val ≤ a.val; rw [OrderedMonoid.one_mul]; exact Preorder.le_refl _)
      inv := .mk (by change a.val ≤ OrderedMonoid.mul OrderedMonoid.one a.val; rw [OrderedMonoid.one_mul]; exact Preorder.le_refl _)
      hom_inv_id := ThinHom.subsingleton _ _ _ _, inv_hom_id := ThinHom.subsingleton _ _ _ _ }
  rightUnitor a :=
    { hom := .mk (by change OrderedMonoid.mul a.val OrderedMonoid.one ≤ a.val; rw [OrderedMonoid.mul_one]; exact Preorder.le_refl _)
      inv := .mk (by change a.val ≤ OrderedMonoid.mul a.val OrderedMonoid.one; rw [OrderedMonoid.mul_one]; exact Preorder.le_refl _)
      hom_inv_id := ThinHom.subsingleton _ _ _ _, inv_hom_id := ThinHom.subsingleton _ _ _ _ }
  left_naturality _ := ThinHom.subsingleton _ _ _ _
  right_naturality _ := ThinHom.subsingleton _ _ _ _

instance (P : Type u) [OrderedMonoid P] : HasPentagon.{0, u} (Thin P) where pentagon _ _ _ _ := ThinHom.subsingleton _ _ _ _
instance (P : Type u) [OrderedMonoid P] : HasTriangle.{0, u} (Thin P) where triangle _ _ := ThinHom.subsingleton _ _ _ _
instance (P : Type u) [OrderedMonoid P] : MonoidalCategory.{0, u} (Thin P) where

/-- Bundled single-parameter preorder object with `CoeSort`. -/
structure PreorderCat : Type (u + 1) where
  carrier : Type u
  str : Preorder carrier

instance : CoeSort PreorderCat.{u} (Type u) where coe P := P.carrier

end Monoidal.Return
