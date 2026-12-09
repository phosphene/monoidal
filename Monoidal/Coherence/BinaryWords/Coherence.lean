import Monoidal.Coherence.BinaryWords.TensorComm
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Coherence (Mac Lane's Coherence Theorem, CWM VII.2)

Proves **Mac Lane's Coherence Theorem** in full generality for an arbitrary `MonoidalCategory B`:
1. `evalPath_append_comm`: Every syntactic path `p : WordPath v w` commutes with `appendIso`.
2. `mac_lane_coherence`: Any two parallel syntactic paths `p₁ p₂ : WordPath v w` evaluate
   to identical morphisms `evalPath b p₁ = evalPath b p₂` in `B`.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- Every syntactic `WordPath v w` commutes with the canonical left-fold `appendIso b x`. -/
theorem evalPath_append_comm {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (b : B) : ∀ {v w : Word} (p : WordPath v w) (x : B),
    (𝟙 x ⊗_hom evalPath b p) ≫ (appendIso b x w).hom =
    (appendIso b x v).hom ≫ (eqToIso (congrArg (iter b x) p.length_eq)).hom
  | _, _, .id _, x => by
    dsimp [evalPath]; rw [tensor_id, IsLeftUnital.id_comp, eqToIso_refl, IsRightUnital.comp_id]
  | _, _, .comp p q, x => by
    dsimp [evalPath]
    rw [tensor_comp_id_left, IsAssociative.assoc, evalPath_append_comm b q x,
        ← IsAssociative.assoc, evalPath_append_comm b p x, IsAssociative.assoc, eqToIso_trans]
  | _, _, .tensor p q, x =>
    append_tensor_step b x (evalPath b p) (evalPath b q) p.length_eq q.length_eq
      (evalPath_append_comm b p x) (evalPath_append_comm b q _)
  | _, _, .assoc u v w, x => append_assoc b x u v w
  | _, _, .assocInv u v w, x =>
    append_of_iso_inv b x (.tensor u (.tensor v w)) (.tensor (.tensor u v) w)
      (HasAssociator.associator (evalObj b u) (evalObj b v) (evalObj b w))
      (WordPath.assoc u v w).length_eq (append_assoc b x u v w)
  | _, _, .leftUnitor w, x => append_leftUnitor b x w
  | _, _, .leftUnitorInv w, x =>
    append_of_iso_inv b x (.tensor .unit w) w
      (HasUnitors.leftUnitor (evalObj b w)) (WordPath.leftUnitor w).length_eq (append_leftUnitor b x w)
  | _, _, .rightUnitor w, x =>
    (append_rightUnitor b x w).trans (IsRightUnital.comp_id (appendIso b x (.tensor w .unit)).hom).symm
  | _, _, .rightUnitorInv w, x =>
    append_of_iso_inv b x (.tensor w .unit) w (HasUnitors.rightUnitor (evalObj b w)) rfl
      ((append_rightUnitor b x w).trans (IsRightUnital.comp_id (appendIso b x (.tensor w .unit)).hom).symm)

/-- **Mac Lane's Coherence Theorem (CWM VII.2, Theorem 1):**
    Any two parallel syntactic coherence paths evaluate to the EXACT same morphism
    in ANY monoidal category `B`. -/
theorem mac_lane_coherence {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (b : B) {v w : Word} (p₁ p₂ : WordPath v w) :
    evalPath b p₁ = evalPath b p₂ := by
  apply cancel_tensor_left_unit
  have h1 := evalPath_append_comm b p₁ 𝟙_M
  have h2 := evalPath_append_comm b p₂ 𝟙_M
  have hEq : (𝟙 (𝟙_M : B) ⊗_hom evalPath b p₁) ≫ (appendIso b 𝟙_M w).hom =
      (𝟙 (𝟙_M : B) ⊗_hom evalPath b p₂) ≫ (appendIso b 𝟙_M w).hom := by rw [h1, h2]
  exact Iso.cancel_right (appendIso b 𝟙_M w) hEq

end Monoidal.Coherence.BinaryWords
