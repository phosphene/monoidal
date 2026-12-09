import Monoidal.Coherence.BinaryWords.AssocComm
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.BinaryWords.TensorComm (Inverse & Tensor Helpers for Coherence)

Atomic helpers keeping `Coherence.lean` well within the `≤ 90`-line micro-module budget.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

theorem append_of_iso_inv {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (b x : B) (v w : Word)
    (e : Iso B (evalObj b v) (evalObj b w)) (hl : length v = length w)
    (h : (𝟙 x ⊗_hom e.hom) ≫ (appendIso b x w).hom =
         (appendIso b x v).hom ≫ (eqToIso (congrArg (iter b x) hl)).hom) :
    (𝟙 x ⊗_hom e.inv) ≫ (appendIso b x v).hom =
    (appendIso b x w).hom ≫ (eqToIso (congrArg (iter b x) hl.symm)).hom := by
  have hInv : (𝟙 x ⊗_hom e.inv) ≫ (𝟙 x ⊗_hom e.hom) = 𝟙 (x ⊗ evalObj b w) := by
    rw [← tensor_comp_id_left, e.inv_hom_id, tensor_id]
  have h1 := congrArg (fun k => ((𝟙 x ⊗_hom e.inv) ≫ k) ≫ (eqToIso (congrArg (iter b x) hl.symm)).hom) h
  rw [← IsAssociative.assoc (𝟙 x ⊗_hom e.inv), hInv, IsLeftUnital.id_comp,
      IsAssociative.assoc (𝟙 x ⊗_hom e.inv), IsAssociative.assoc (appendIso b x v).hom,
      eqToIso_trans, eqToIso_refl, IsRightUnital.comp_id] at h1
  exact h1.symm

theorem tensor_split_mid {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    {a b c d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : d ⟶ e) :
    ((f ≫ g) ⊗_hom h) = (f ⊗_hom 𝟙 d) ≫ (𝟙 b ⊗_hom h) ≫ (g ⊗_hom 𝟙 e) := by
  rw [← tensor_comp, ← tensor_comp, IsLeftUnital.id_comp, IsRightUnital.comp_id,
      IsLeftUnital.id_comp]

theorem append_tensor_step {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (b x : B) {u u' v v' : Word}
    (fp : evalObj b u ⟶ evalObj b u') (fq : evalObj b v ⟶ evalObj b v')
    (hp : length u = length u') (hq : length v = length v')
    (ihp : (𝟙 x ⊗_hom fp) ≫ (appendIso b x u').hom =
           (appendIso b x u).hom ≫ (eqToIso (congrArg (iter b x) hp)).hom)
    (ihq : (𝟙 (iter b x (length u)) ⊗_hom fq) ≫ (appendIso b (iter b x (length u)) v').hom =
           (appendIso b (iter b x (length u)) v).hom ≫
           (eqToIso (congrArg (iter b (iter b x (length u))) hq)).hom) :
    (𝟙 x ⊗_hom (fp ⊗_hom fq)) ≫ (appendIso b x (.tensor u' v')).hom =
    (appendIso b x (.tensor u v)).hom ≫
    (eqToIso (congrArg (iter b x) (show length (.tensor u v) = length (.tensor u' v') by
      dsimp [length]; rw [hp, hq]))).hom := by
  have hNat := HasAssociator.naturality (𝟙 x) fp fq
  have hNatQ := appendIso_natural b (eqToIso (congrArg (iter b x) hp)).hom v'
  have hSum : iter b x (length u + length v) = iter b x (length u' + length v') :=
    congrArg (iter b x) (by rw [hp, hq])
  have hStep1 :
      (𝟙 x ⊗_hom (fp ⊗_hom fq)) ≫
      (HasAssociator.associator x (evalObj b u') (evalObj b v')).hom ≫
      ((appendIso b x u').hom ⊗_hom 𝟙 (evalObj b v')) =
      (HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
      ((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v)) ≫
      (𝟙 (iter b x (length u)) ⊗_hom fq) ≫
      ((eqToIso (congrArg (iter b x) hp)).hom ⊗_hom 𝟙 (evalObj b v')) := by
    rw [← IsAssociative.assoc, hNat, IsAssociative.assoc,
        ← tensor_comp, IsRightUnital.comp_id, ihp, tensor_split_mid]
  change (𝟙 x ⊗_hom (fp ⊗_hom fq)) ≫
      (((HasAssociator.associator x (evalObj b u') (evalObj b v')).hom ≫
        ((appendIso b x u').hom ⊗_hom 𝟙 (evalObj b v'))) ≫
       ((appendIso b (iter b x (length u')) v').hom ≫
        (eqToIso (iter_add b x (length u') (length v'))).hom)) =
    (((HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
      ((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v))) ≫
     ((appendIso b (iter b x (length u)) v).hom ≫
      (eqToIso (iter_add b x (length u) (length v))).hom)) ≫
    (eqToIso hSum).hom
  rw [← IsAssociative.assoc (𝟙 x ⊗_hom _), ← IsAssociative.assoc (𝟙 x ⊗_hom _),
      IsAssociative.assoc (𝟙 x ⊗_hom _), hStep1]
  simp only [IsAssociative.assoc]
  rw [← IsAssociative.assoc ((eqToIso (congrArg (iter b x) hp)).hom ⊗_hom 𝟙 (evalObj b v')),
      hNatQ, ← IsAssociative.assoc (𝟙 (iter b x (length u)) ⊗_hom fq),
      ← IsAssociative.assoc (𝟙 (iter b x (length u)) ⊗_hom fq), ihq]
  simp only [IsAssociative.assoc, iterMap_eqToIso, eqToIso_trans]

end Monoidal.Coherence.BinaryWords
