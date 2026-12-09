import Monoidal.Ground.Algebra.ZMod5
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.Model.BraidedZMod.Braided
import Monoidal.Limit.Filtered

/-!
# Tests.Models.Independence (7 Formal Separating Counter-Models)

Proves kernel independence theorems showing that decomposed algebraic mixins are mutually
independent and non-vacuous. Every counter-model uses a dedicated wrapper type (zero global
collisions on `Unit`, `Nat`, or `Bool`).
-/

namespace Tests.Models.Independence

open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.Model.BraidedZMod
open Monoidal.Limit

/-! ## 1. `HasComp` without `IsAssociative` (`SubMagma`) -/

inductive SubMagmaObj where | pt deriving DecidableEq
structure SubMagmaHom where val : Int deriving DecidableEq

instance : Quiver.{0, 0} SubMagmaObj where Hom _ _ := SubMagmaHom
instance : HasComp.{0, 0} SubMagmaObj where comp f g := ⟨f.val - g.val⟩

theorem sub_not_associative :
    ¬ (∀ (W X Y Z : SubMagmaObj) (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        (f ≫ g) ≫ h = f ≫ (g ≫ h)) := by
  intro hAssoc
  have contra := hAssoc .pt .pt .pt .pt ⟨10⟩ ⟨5⟩ ⟨2⟩
  dsimp [HasComp.comp] at contra
  injection contra with hEq; omega

/-! ## 2. `IsLeftUnital` without `IsRightUnital` (`RightProjCat`) -/

inductive RightProjObj where | pt deriving DecidableEq
structure RightProjHom where val : Nat deriving DecidableEq

instance : Quiver.{0, 0} RightProjObj where Hom _ _ := RightProjHom
instance : HasId.{0, 0} RightProjObj where id _ := ⟨0⟩
instance : HasComp.{0, 0} RightProjObj where comp _ g := g
instance : IsLeftUnital.{0, 0} RightProjObj where id_comp _ := rfl

theorem right_proj_not_right_unital :
    ¬ (∀ (X Y : RightProjObj) (f : X ⟶ Y), f ≫ 𝟙 Y = f) := by
  intro hU
  have contra := hU .pt .pt ⟨1⟩
  dsimp [HasComp.comp, HasId.id] at contra
  injection contra with hEq; omega

/-! ## 3. `IsRightUnital` without `IsLeftUnital` (`LeftProjCat`) -/

inductive LeftProjObj where | pt deriving DecidableEq
structure LeftProjHom where val : Nat deriving DecidableEq

instance : Quiver.{0, 0} LeftProjObj where Hom _ _ := LeftProjHom
instance : HasId.{0, 0} LeftProjObj where id _ := ⟨0⟩
instance : HasComp.{0, 0} LeftProjObj where comp f _ := f
instance : IsRightUnital.{0, 0} LeftProjObj where comp_id _ := rfl

theorem left_proj_not_left_unital :
    ¬ (∀ (X Y : LeftProjObj) (f : X ⟶ Y), 𝟙 X ≫ f = f) := by
  intro hU
  have contra := hU .pt .pt ⟨1⟩
  dsimp [HasComp.comp, HasId.id] at contra
  injection contra with hEq; omega

/-! ## 4. `HasTensor + HasAssociator` without `HasPentagon` (`TwistedAssocCat`) -/

private def z2 : ZMod5 := ⟨2, by decide⟩
private def z3 : ZMod5 := ⟨3, by decide⟩
private theorem z2_z3 : ZMod5.mul z2 z3 = ZMod5.one := by decide
private theorem z3_z2 : ZMod5.mul z3 z2 = ZMod5.one := by decide

private theorem zmod5_interchange (a b c d : ZMod5) :
    ZMod5.mul (ZMod5.mul a b) (ZMod5.mul c d) = ZMod5.mul (ZMod5.mul a c) (ZMod5.mul b d) := by
  change (a * b) * (c * d) = (a * c) * (b * d)
  rw [ZMod5.mul_assoc, ← ZMod5.mul_assoc b c d, ZMod5.mul_comm b c,
      ZMod5.mul_assoc c b d, ← ZMod5.mul_assoc]

inductive TwistedAssocObj where | pt deriving DecidableEq

instance : Quiver.{0, 0} TwistedAssocObj where Hom _ _ := ZMod5
instance : HasId.{0, 0} TwistedAssocObj where id _ := ZMod5.one
instance : HasComp.{0, 0} TwistedAssocObj where comp f g := ZMod5.mul f g
instance : IsAssociative.{0, 0} TwistedAssocObj where assoc f g h := ZMod5.mul_assoc f g h
instance : IsLeftUnital.{0, 0} TwistedAssocObj where id_comp f := ZMod5.one_mul f
instance : IsRightUnital.{0, 0} TwistedAssocObj where comp_id f := ZMod5.mul_one f
instance : IsUnital.{0, 0} TwistedAssocObj where
instance : Category.{0, 0} TwistedAssocObj where

def twistedAssocTensor : (TwistedAssocObj × TwistedAssocObj) ⥤ TwistedAssocObj where
  obj _ := .pt
  map f := ZMod5.mul f.fst f.snd
  map_id _ := ZMod5.one_mul ZMod5.one
  map_comp f g := zmod5_interchange f.fst g.fst f.snd g.snd

instance : HasTensor.{0, 0} TwistedAssocObj where tensor := twistedAssocTensor; unit := .pt

instance : HasAssociator.{0, 0} TwistedAssocObj where
  associator _ _ _ := { hom := z2, inv := z3, hom_inv_id := z2_z3, inv_hom_id := z3_z2 }
  naturality f g h := by
    let f' : ZMod5 := f; let g' : ZMod5 := g; let h' : ZMod5 := h
    change (f' * (g' * h')) * z2 = z2 * ((f' * g') * h')
    rw [ZMod5.mul_assoc f' g' h', ZMod5.mul_comm _ z2]

theorem twisted_assoc_fails_pentagon :
    ¬ (∀ (a b c d : TwistedAssocObj),
        ((HasAssociator.associator a b c).hom ⊗_hom 𝟙 d) ≫
        (HasAssociator.associator a (b ⊗ c) d).hom ≫
        (𝟙 a ⊗_hom (HasAssociator.associator b c d).hom) =
        (HasAssociator.associator (a ⊗ b) c d).hom ≫
        (HasAssociator.associator a b (c ⊗ d)).hom) := by
  intro hP
  have h := hP .pt .pt .pt .pt
  dsimp [HasComp.comp, tensorHom, HasTensor.tensor, twistedAssocTensor,
         HasAssociator.associator, HasId.id] at h
  have hEq : (z2.mul ZMod5.one).mul (z2.mul (ZMod5.one.mul z2)) = z2.mul z2 := h
  exact absurd hEq (by decide)

/-! ## 5. `HasTensor + HasAssociator + HasUnitors` without `HasTriangle` (`TwistedUnitorCat`) -/

inductive TwistedUnitorObj where | pt deriving DecidableEq

instance : Quiver.{0, 0} TwistedUnitorObj where Hom _ _ := ZMod5
instance : HasId.{0, 0} TwistedUnitorObj where id _ := ZMod5.one
instance : HasComp.{0, 0} TwistedUnitorObj where comp f g := ZMod5.mul f g
instance : IsAssociative.{0, 0} TwistedUnitorObj where assoc f g h := ZMod5.mul_assoc f g h
instance : IsLeftUnital.{0, 0} TwistedUnitorObj where id_comp f := ZMod5.one_mul f
instance : IsRightUnital.{0, 0} TwistedUnitorObj where comp_id f := ZMod5.mul_one f
instance : IsUnital.{0, 0} TwistedUnitorObj where
instance : Category.{0, 0} TwistedUnitorObj where

def twistedUnitorTensor : (TwistedUnitorObj × TwistedUnitorObj) ⥤ TwistedUnitorObj where
  obj _ := .pt
  map f := ZMod5.mul f.fst f.snd
  map_id _ := ZMod5.one_mul ZMod5.one
  map_comp f g := zmod5_interchange f.fst g.fst f.snd g.snd

instance : HasTensor.{0, 0} TwistedUnitorObj where tensor := twistedUnitorTensor; unit := .pt

instance : HasAssociator.{0, 0} TwistedUnitorObj where
  associator _ _ _ := Iso.refl (C := TwistedUnitorObj) .pt
  naturality f g h := by
    let f' : ZMod5 := f; let g' : ZMod5 := g; let h' : ZMod5 := h
    change (f' * (g' * h')) * (1 : ZMod5) = (1 : ZMod5) * ((f' * g') * h')
    rw [ZMod5.mul_one, ZMod5.one_mul, ZMod5.mul_assoc]

instance : HasUnitors.{0, 0} TwistedUnitorObj where
  leftUnitor _ := { hom := z2, inv := z3, hom_inv_id := z2_z3, inv_hom_id := z3_z2 }
  rightUnitor _ := Iso.refl (C := TwistedUnitorObj) .pt
  left_naturality f := by
    let f' : ZMod5 := f
    change ((1 : ZMod5) * f') * z2 = z2 * f'
    rw [ZMod5.one_mul, ZMod5.mul_comm]
  right_naturality f := by
    let f' : ZMod5 := f
    change (f' * (1 : ZMod5)) * (1 : ZMod5) = (1 : ZMod5) * f'
    rw [ZMod5.mul_one, ZMod5.mul_one, ZMod5.one_mul]

theorem twisted_unitor_fails_triangle :
    ¬ (∀ (a c : TwistedUnitorObj),
        (HasAssociator.associator a 𝟙_M c).hom ≫ (𝟙 a ⊗_hom (HasUnitors.leftUnitor c).hom) =
        (HasUnitors.rightUnitor a).hom ⊗_hom 𝟙 c) := by
  intro hT
  have h := hT .pt .pt
  dsimp [HasComp.comp, tensorHom, HasTensor.tensor, twistedUnitorTensor,
         HasAssociator.associator, HasUnitors.leftUnitor, HasUnitors.rightUnitor,
         Iso.refl, HasId.id] at h
  have hEq : ZMod5.one.mul (ZMod5.one.mul z2) = ZMod5.one.mul ZMod5.one := h
  exact absurd hEq (by decide)

/-! ## 6. `BraidedMonoidalCategory` without `SymmetricMonoidalCategory` (`BraidedZMod`) -/

theorem braided_not_symmetric :
    ¬ (∀ (a b : BraidedObj),
        (BraidedMonoidalCategory.braiding a b).hom ≫
        (BraidedMonoidalCategory.braiding b a).hom = 𝟙 (a ⊗ b)) := by
  intro hS
  exact braiding_not_symmetric (hS ⟨1⟩ ⟨1⟩)

/-! ## 7. `Category` without `IsFiltered` (`DiscreteTwo`) -/

structure DiscreteTwo where
  val : Bool
  deriving DecidableEq

inductive DiscreteTwoHom (X Y : DiscreteTwo) : Type 0 where
  | mk (eq : X = Y) : DiscreteTwoHom X Y

instance : Quiver.{0, 0} DiscreteTwo where Hom := DiscreteTwoHom
instance : HasId.{0, 0} DiscreteTwo where id _ := .mk rfl
instance : HasComp.{0, 0} DiscreteTwo where comp f g := .mk (f.1.trans g.1)
instance : IsAssociative.{0, 0} DiscreteTwo where assoc f g h := by cases f; cases g; cases h; rfl
instance : IsLeftUnital.{0, 0} DiscreteTwo where id_comp f := by cases f; rfl
instance : IsRightUnital.{0, 0} DiscreteTwo where comp_id f := by cases f; rfl
instance : IsUnital.{0, 0} DiscreteTwo where
instance : Category.{0, 0} DiscreteTwo where

theorem discrete_two_not_filtered : ¬ Nonempty (HasUpperBounds DiscreteTwo) := by
  intro ⟨hb⟩
  have hL : (⟨false⟩ : DiscreteTwo) = hb.bound ⟨false⟩ ⟨true⟩ := (hb.toBoundLeft ⟨false⟩ ⟨true⟩).1
  have hR : (⟨true⟩ : DiscreteTwo) = hb.bound ⟨false⟩ ⟨true⟩ := (hb.toBoundRight ⟨false⟩ ⟨true⟩).1
  have hEq : (⟨false⟩ : DiscreteTwo) = ⟨true⟩ := hL.trans hR.symm
  cases hEq

end Tests.Models.Independence
