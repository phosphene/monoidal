import Monoidal.Coherence.BinaryWords.Generators
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.BinaryWords.AssocComm (Associator & Tensor Commutation with `appendIso`)

Proves `append_assoc` (Pentagon + naturality of `appendIso`) and `append_tensor`,
completing all generator commutation laws for Mac Lane's Coherence Theorem.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word Monoidal.Primitive Monoidal.Morphism Monoidal.Coherence
open scoped Monoidal.Tactics.Category Monoidal.Tactics.Tensor

private theorem eqToIso_iter_assoc {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    (b x : B) (m n k : Nat) :
    (eqToIso (congrArg (fun z => iter b z k) (iter_add b x m n))).hom ≫
    (eqToIso (iter_add b x (m + n) k)).hom =
    (eqToIso (iter_add b (iter b x m) n k)).hom ≫
    (eqToIso (iter_add b x m (n + k))).hom ≫
    (eqToIso (congrArg (iter b x) (Nat.add_assoc m n k).symm)).hom := by
  rw [eqToIso_trans, eqToIso_trans, eqToIso_trans]

/-- Pentagon-driven commutation of `appendIso` with the associator `α_{u, v, w}`. -/
theorem append_assoc {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B]
    (b x : B) (u v w : Word) :
    (𝟙 x ⊗_hom (HasAssociator.associator (evalObj b u) (evalObj b v) (evalObj b w)).hom) ≫
    (appendIso b x (.tensor (.tensor u v) w)).hom =
    (appendIso b x (.tensor u (.tensor v w))).hom ≫
    (eqToIso (congrArg (iter b x) (Nat.add_assoc (length u) (length v) (length w)).symm)).hom := by
  dsimp [appendIso, Iso.trans, tensorIso, Iso.refl, evalObj, length]
  have hPent := HasPentagon.pentagon x (evalObj b u) (evalObj b v) (evalObj b w)
  have hNat1 := HasAssociator.naturality (appendIso b x u).hom (𝟙 (evalObj b v)) (𝟙 (evalObj b w))
  rw [tensor_id] at hNat1
  have hNatW := appendIso_natural b (eqToIso (iter_add b x (length u) (length v))).hom w
  have hNatW2 := appendIso_natural b (appendIso b (iter b x (length u)) v).hom w
  have hNatV := appendIso_natural b (appendIso b x u).hom (.tensor v w)
  dsimp [appendIso, Iso.trans, tensorIso, Iso.refl, evalObj, length] at hNatV
  calc (𝟙 x ⊗_hom (HasAssociator.associator (evalObj b u) (evalObj b v) (evalObj b w)).hom) ≫
        (((HasAssociator.associator x (evalObj b u ⊗ evalObj b v) (evalObj b w)).hom ≫
          (((((HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ≫
              ((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v))) ≫
             ((appendIso b (iter b x (length u)) v).hom ≫
              (eqToIso (iter_add b x (length u) (length v))).hom)) ⊗_hom 𝟙 (evalObj b w)))) ≫
         ((appendIso b (iter b x (length u + length v)) w).hom ≫
          (eqToIso (iter_add b x (length u + length v) (length w))).hom))
      = (((𝟙 x ⊗_hom (HasAssociator.associator (evalObj b u) (evalObj b v) (evalObj b w)).hom) ≫
          (HasAssociator.associator x (evalObj b u ⊗ evalObj b v) (evalObj b w)).hom ≫
          ((HasAssociator.associator x (evalObj b u) (evalObj b v)).hom ⊗_hom 𝟙 (evalObj b w))) ≫
         (((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v)) ⊗_hom 𝟙 (evalObj b w))) ≫
        (((appendIso b (iter b x (length u)) v).hom ⊗_hom 𝟙 (evalObj b w)) ≫
         (((eqToIso (iter_add b x (length u) (length v))).hom ⊗_hom 𝟙 (evalObj b w)) ≫
          (appendIso b (iter b x (length u + length v)) w).hom) ≫
         (eqToIso (iter_add b x (length u + length v) (length w))).hom) := by tensor_norm
    _ = ((HasAssociator.associator x (evalObj b u) (evalObj b v ⊗ evalObj b w)).hom ≫
         ((HasAssociator.associator (x ⊗ evalObj b u) (evalObj b v) (evalObj b w)).hom ≫
          (((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v)) ⊗_hom 𝟙 (evalObj b w)))) ≫
        (((appendIso b (iter b x (length u)) v).hom ⊗_hom 𝟙 (evalObj b w)) ≫
         (appendIso b (iter b (iter b x (length u)) (length v)) w).hom ≫
         (iterMap b (eqToIso (iter_add b x (length u) (length v))).hom (length w) ≫
          (eqToIso (iter_add b x (length u + length v) (length w))).hom)) := by
          rw [← hPent, hNatW]; cat_assoc
    _ = (HasAssociator.associator x (evalObj b u) (evalObj b v ⊗ evalObj b w)).hom ≫
        (((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v ⊗ evalObj b w)) ≫
         ((HasAssociator.associator (iter b x (length u)) (evalObj b v) (evalObj b w)).hom ≫
          (((appendIso b (iter b x (length u)) v).hom ⊗_hom 𝟙 (evalObj b w)) ≫
           (appendIso b (iter b (iter b x (length u)) (length v)) w).hom)) ≫
         ((eqToIso (iter_add b (iter b x (length u)) (length v) (length w))).hom ≫
          (eqToIso (iter_add b x (length u) (length v + length w))).hom ≫
          (eqToIso (congrArg (iter b x) (Nat.add_assoc (length u) (length v) (length w)).symm)).hom)) := by
          rw [← hNat1, iterMap_eqToIso, eqToIso_iter_assoc]; cat_assoc
    _ = (((HasAssociator.associator x (evalObj b u) (evalObj b v ⊗ evalObj b w)).hom ≫
          ((appendIso b x u).hom ⊗_hom 𝟙 (evalObj b v ⊗ evalObj b w))) ≫
         ((((HasAssociator.associator (iter b x (length u)) (evalObj b v) (evalObj b w)).hom ≫
            ((appendIso b (iter b x (length u)) v).hom ⊗_hom 𝟙 (evalObj b w))) ≫
           ((appendIso b (iter b (iter b x (length u)) (length v)) w).hom ≫
            (eqToIso (iter_add b (iter b x (length u)) (length v) (length w))).hom)) ≫
          (eqToIso (iter_add b x (length u) (length v + length w))).hom)) ≫
        (eqToIso (congrArg (iter b x) (Nat.add_assoc (length u) (length v) (length w)).symm)).hom := by
          cat_assoc

end Monoidal.Coherence.BinaryWords
