import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Unitors
import Monoidal.Tactics.Category
import Monoidal.Tactics.Tensor

universe v u

/-!
# Monoidal.Coherence.Kelly.Helpers (Faithfulness of `(- ⊗ I)` and `(I ⊗ -)` & Tensor Isos)

Atomic cancellation lemmas powering Kelly's 1964 derivations:
- `tensorIso`: Bifunctorial tensor of two isomorphisms is an isomorphism.
- `cancel_tensor_right_unit`: `f ⊗_hom 𝟙 𝟙_M = g ⊗_hom 𝟙 𝟙_M → f = g` (via `right_naturality`).
- `cancel_tensor_left_unit`: `𝟙 𝟙_M ⊗_hom f = 𝟙 𝟙_M ⊗_hom g → f = g` (via `left_naturality`).
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor

/-- Tensor product of two isomorphisms is an isomorphism. -/
def tensorIso {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    {X X' Y Y' : B} (e₁ : Iso B X X') (e₂ : Iso B Y Y') : Iso B (X ⊗ Y) (X' ⊗ Y') where
  hom := e₁.hom ⊗_hom e₂.hom
  inv := e₁.inv ⊗_hom e₂.inv
  hom_inv_id := by rw [← tensor_comp, e₁.hom_inv_id, e₂.hom_inv_id, tensor_id]
  inv_hom_id := by rw [← tensor_comp, e₁.inv_hom_id, e₂.inv_hom_id, tensor_id]

/-- Faithfulness of `(- ⊗ I)`: if `f ⊗ 𝟙_I = g ⊗ 𝟙_I`, then `f = g`. -/
theorem cancel_tensor_right_unit {B : Type u} [Category.{v} B] [HasTensor.{v} B] [HasUnitors.{v} B]
    {X Y : B} {f g : X ⟶ Y} (h : (f ⊗_hom 𝟙 (𝟙_M : B)) = (g ⊗_hom 𝟙 (𝟙_M : B))) : f = g := by
  have h1 : (HasUnitors.rightUnitor X).hom ≫ f = (HasUnitors.rightUnitor X).hom ≫ g := by
    rw [← HasUnitors.right_naturality f, ← HasUnitors.right_naturality g, h]
  iso_cancel_left

/-- Faithfulness of `(I ⊗ -)`: if `𝟙_I ⊗ f = 𝟙_I ⊗ g`, then `f = g`. -/
theorem cancel_tensor_left_unit {B : Type u} [Category.{v} B] [HasTensor.{v} B] [HasUnitors.{v} B]
    {X Y : B} {f g : X ⟶ Y} (h : (𝟙 (𝟙_M : B) ⊗_hom f) = (𝟙 (𝟙_M : B) ⊗_hom g)) : f = g := by
  have h1 : (HasUnitors.leftUnitor X).hom ≫ f = (HasUnitors.leftUnitor X).hom ≫ g := by
    rw [← HasUnitors.left_naturality f, ← HasUnitors.left_naturality g, h]
  iso_cancel_left

end Monoidal.Coherence
