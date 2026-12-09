import Monoidal.Coherence.Kelly
import Monoidal.Coherence.BinaryWords.Append
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Generators (Naturality & Unitor Commutation)

Proves `appendIso_natural`, `append_leftUnitor` (Triangle), and `append_rightUnitor` (Kelly).
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

theorem appendIso_natural {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (b : B) {x y : B} (f : x ⟶ y) (w : Word) :
    (f ⊗_hom 𝟙 (evalObj b w)) ≫ (appendIso b y w).hom =
    (appendIso b x w).hom ≫ iterMap b f (length w) := by
  induction w generalizing x y with
  | unit => exact HasUnitors.right_naturality f
  | var =>
    change (f ⊗_hom 𝟙 b) ≫ 𝟙 (y ⊗ b) = 𝟙 (x ⊗ b) ≫ (f ⊗_hom 𝟙 b)
    cat_assoc
  | tensor u v ihu ihv =>
    dsimp [appendIso, Iso.trans, tensorIso, Iso.refl, evalObj, length]
    have hNat := HasAssociator.naturality f (𝟙 (evalObj b u)) (𝟙 (evalObj b v))
    rw [tensor_id] at hNat
    calc (f ⊗_hom 𝟙 (evalObj b u ⊗ evalObj b v)) ≫
          (((HasAssociator.associator y (evalObj b u) (evalObj b v)).hom ≫
            ((appendIso b y u).hom ⊗_hom 𝟙 (evalObj b v))) ≫
           ((appendIso b (iter b y (length u)) v).hom ≫ (eqToIso (iter_add b y (length u) (length v))).hom))
        = ((f ⊗_hom 𝟙 (evalObj b u ⊗ evalObj b v)) ≫
           (HasAssociator.associator y (evalObj b u) (evalObj b v)).hom) ≫
          (((appendIso b y u).hom ⊗_hom 𝟙 (evalObj b v)) ≫
           (appendIso b (iter b y (length u)) v).hom ≫ (eqToIso (iter_add b y (length u) (length v))).hom) := by
            cat_assoc
      _ = (HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
          ((((f ⊗_hom 𝟙 (evalObj b u)) ≫ (appendIso b y u).hom) ⊗_hom 𝟙 (evalObj b v)) ≫
           (appendIso b (iter b y (length u)) v).hom ≫ (eqToIso (iter_add b y (length u) (length v))).hom) := by
            rw [hNat]; tensor_norm
      _ = (HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
          (((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v)) ≫
           ((iterMap b f (length u) ⊗_hom 𝟙 (evalObj b v)) ≫
            (appendIso b (iter b y (length u)) v).hom) ≫ (eqToIso (iter_add b y (length u) (length v))).hom) := by
            rw [ihu f]; tensor_norm
      _ = (HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
          (((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v)) ≫
           (appendIso b (iter b x (length u)) v).hom ≫
           (iterMap b (iterMap b f (length u)) (length v) ≫ (eqToIso (iter_add b y (length u) (length v))).hom)) := by
            rw [ihv (iterMap b f (length u))]; cat_assoc
      _ = (((HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
            ((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v))) ≫
           ((appendIso b (iter b x (length u)) v).hom ≫ (eqToIso (iter_add b x (length u) (length v))).hom)) ≫
          iterMap b f (length u + length v) := by
            rw [iterMap_natural_add b f (length u) (length v)]; cat_assoc

theorem append_leftUnitor {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasTriangle.{v} B] (b x : B) (w : Word) :
    (𝟙 x ⊗_hom (HasUnitors.leftUnitor (evalObj b w)).hom) ≫ (appendIso b x w).hom =
    (appendIso b x (.tensor .unit w)).hom ≫ (eqToIso (by dsimp [length]; rw [Nat.zero_add])).hom := by
  have h0 : iter b x (length w) = iter b x (0 + length w) := iter_add b x 0 (length w)
  change (𝟙 x ⊗_hom (HasUnitors.leftUnitor (evalObj b w)).hom) ≫ (appendIso b x w).hom =
    (((HasAssociator.associator x 𝟙_M (evalObj b w)).hom ≫
      ((HasUnitors.rightUnitor x).hom ⊗_hom 𝟙 (evalObj b w))) ≫
     ((appendIso b x w).hom ≫ (eqToIso h0).hom)) ≫
    (eqToIso (congrArg (iter b x) (Nat.zero_add (length w)))).hom
  rw [← HasTriangle.triangle x (evalObj b w), IsAssociative.assoc, IsAssociative.assoc,
      IsAssociative.assoc, IsAssociative.assoc, eqToIso_trans, eqToIso_refl, IsRightUnital.comp_id]

theorem append_rightUnitor {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (b x : B) (w : Word) :
    (𝟙 x ⊗_hom (HasUnitors.rightUnitor (evalObj b w)).hom) ≫ (appendIso b x w).hom =
    (appendIso b x (.tensor w .unit)).hom := by
  change (𝟙 x ⊗_hom (HasUnitors.rightUnitor (evalObj b w)).hom) ≫ (appendIso b x w).hom =
    ((HasAssociator.associator x (evalObj b w) 𝟙_M).hom ≫ ((appendIso b x w).hom ⊗_hom 𝟙 𝟙_M)) ≫
    ((HasUnitors.rightUnitor (iter b x (length w))).hom ≫ 𝟙 (iter b x (length w)))
  rw [← kelly_right_unitor_tensor x (evalObj b w), IsRightUnital.comp_id,
      IsAssociative.assoc, ← HasUnitors.right_naturality (appendIso b x w).hom, ← IsAssociative.assoc]

end Monoidal.Coherence.BinaryWords
