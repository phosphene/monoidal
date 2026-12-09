import Monoidal.Ground.Word
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Kelly.Helpers
import Monoidal.Coherence.BinaryWords.Path
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Append (Left-Fold Normalization Isomorphism)

Constructs the canonical left-fold evaluation `iter b x n`, equality transport `eqToIso`,
and the isomorphism `appendIso b x w : x ⊗ evalObj b w ≅ iter b x (length w)`.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word Monoidal.Primitive Monoidal.Morphism Monoidal.Coherence
open scoped Monoidal.Tactics.Category Monoidal.Tactics.Tensor

/-- Canonical isomorphism induced by an object equality `X = Y`. -/
def eqToIso {B : Type u} [Category.{v} B] {X Y : B} (h : X = Y) : Iso B X Y := h ▸ Iso.refl X

theorem eqToIso_refl {B : Type u} [Category.{v} B] {X : B} (h : X = X) : (eqToIso h).hom = 𝟙 X := rfl

theorem eqToIso_trans {B : Type u} [Category.{v} B] {X Y Z : B} (h₁ : X = Y) (h₂ : Y = Z) :
    (eqToIso h₁).hom ≫ (eqToIso h₂).hom = (eqToIso (h₁.trans h₂)).hom := by
  subst h₁; subst h₂; exact IsLeftUnital.id_comp _

theorem eqToIso_tensor_right {B : Type u} [Category.{v} B] [HasTensor.{v} B] {x y : B} (h : x = y) (b : B) :
    (eqToIso (congrArg (· ⊗ b) h)).hom = (eqToIso h).hom ⊗_hom 𝟙 b := by
  subst h; exact (tensor_id x b).symm

/-- Left-iterated tensor product `((x ⊗ b) ⊗ ... ⊗ b)` (`n` times). -/
def iter {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B] (b x : B) : Nat → B
  | 0 => x
  | n + 1 => iter b x n ⊗ b

theorem iter_add {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b x : B) (m n : Nat) : iter b (iter b x m) n = iter b x (m + n) := by
  induction n with | zero => rfl | succ _ ih => exact congrArg (· ⊗ b) ih

/-- Action of `iter b - n` on a morphism `f : x ⟶ y`. -/
def iterMap {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b : B) {x y : B} (f : x ⟶ y) : (n : Nat) → (iter b x n ⟶ iter b y n)
  | 0 => f
  | n + 1 => iterMap b f n ⊗_hom 𝟙 b

theorem iterMap_id {B : Type u} [Category.{v} B] [HasTensor.{v} B] (b x : B) (n : Nat) :
    iterMap b (𝟙 x) n = 𝟙 (iter b x n) := by
  induction n with | zero => rfl | succ _ ih => dsimp [iterMap]; rw [ih, tensor_id]; rfl

theorem iterMap_eqToIso {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    (b : B) {x y : B} (h : x = y) (n : Nat) :
    iterMap b (eqToIso h).hom n = (eqToIso (congrArg (fun z => iter b z n) h)).hom := by
  subst h; exact iterMap_id b x n

theorem iterMap_natural_add {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    (b : B) {x y : B} (f : x ⟶ y) (m n : Nat) :
    iterMap b (iterMap b f m) n ≫ (eqToIso (iter_add b y m n)).hom =
    (eqToIso (iter_add b x m n)).hom ≫ iterMap b f (m + n) := by
  induction n with
  | zero =>
    change iterMap b f m ≫ 𝟙 (iter b y m) = 𝟙 (iter b x m) ≫ iterMap b f m
    cat_assoc
  | succ k ih =>
    change (iterMap b (iterMap b f m) k ⊗_hom 𝟙 b) ≫
        (eqToIso (congrArg (· ⊗ b) (iter_add b y m k))).hom =
      (eqToIso (congrArg (· ⊗ b) (iter_add b x m k))).hom ≫
        (iterMap b f (m + k) ⊗_hom 𝟙 b)
    rw [eqToIso_tensor_right (iter_add b y m k) b, eqToIso_tensor_right (iter_add b x m k) b,
        ← tensor_comp_id_right, ih, tensor_comp_id_right]

/-- Canonical left-fold isomorphism `x ⊗ evalObj b w ≅ iter b x (length w)`. -/
def appendIso {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (b x : B) :
    (w : Word) → Iso B (x ⊗ evalObj b w) (iter b x (length w))
  | .unit => HasUnitors.rightUnitor x
  | .var => Iso.refl (x ⊗ b)
  | .tensor u v =>
    ((HasAssociator.associator x (evalObj b u) (evalObj b v)).trans
      (tensorIso (appendIso b x u) (Iso.refl (evalObj b v)))).trans
      ((appendIso b (iter b x (length u)) v).trans (eqToIso (iter_add b x (length u) (length v))))

end Monoidal.Coherence.BinaryWords
