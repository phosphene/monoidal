import Monoidal.Primitive
import Monoidal.Morphism.Iso

universe v u

/-!
# Monoidal.Morphism.IsoCancel (Deterministic Isomorphism Cancellation Lemmas)

Atomic cancellation lemmas backing the `iso_cancel_left` and `iso_cancel_right`
micro-tactics so generated kernel proof terms remain minimal and transparent.
-/

namespace Monoidal.Morphism

open Monoidal.Primitive

theorem Iso.cancel_left {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) {f g : Y ⟶ Z} (h : e.hom ≫ f = e.hom ≫ g) : f = g := by
  have h1 : e.inv ≫ (e.hom ≫ f) = e.inv ≫ (e.hom ≫ g) := congrArg (HasComp.comp e.inv) h
  rw [← IsAssociative.assoc, ← IsAssociative.assoc, e.inv_hom_id,
      IsLeftUnital.id_comp, IsLeftUnital.id_comp] at h1
  exact h1

theorem Iso.cancel_right {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C Y Z) {f g : X ⟶ Y} (h : f ≫ e.hom = g ≫ e.hom) : f = g := by
  have h1 : (f ≫ e.hom) ≫ e.inv = (g ≫ e.hom) ≫ e.inv := congrArg (fun k => k ≫ e.inv) h
  rw [IsAssociative.assoc, IsAssociative.assoc, e.hom_inv_id,
      IsRightUnital.comp_id, IsRightUnital.comp_id] at h1
  exact h1

theorem Iso.cancel_inv_left {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) {f g : X ⟶ Z} (h : e.inv ≫ f = e.inv ≫ g) : f = g :=
  Iso.cancel_left e.symm h

theorem Iso.cancel_inv_right {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C Y Z) {f g : X ⟶ Z} (h : f ≫ e.inv = g ≫ e.inv) : f = g :=
  Iso.cancel_right e.symm h

theorem Iso.eq_comp_inv {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C Y Z) {f : X ⟶ Y} {g : X ⟶ Z} (h : f ≫ e.hom = g) : f = g ≫ e.inv := by
  rw [← h, IsAssociative.assoc, e.hom_inv_id, IsRightUnital.comp_id]

theorem Iso.inv_comp_eq {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) {f : Y ⟶ Z} {g : X ⟶ Z} (h : e.hom ≫ f = g) : f = e.inv ≫ g := by
  rw [← h, ← IsAssociative.assoc, e.inv_hom_id, IsLeftUnital.id_comp]

theorem Iso.hom_inv_id_assoc {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) (f : X ⟶ Z) : e.hom ≫ (e.inv ≫ f) = f := by
  rw [← IsAssociative.assoc, e.hom_inv_id, IsLeftUnital.id_comp]

theorem Iso.inv_hom_id_assoc {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) (f : Y ⟶ Z) : e.inv ≫ (e.hom ≫ f) = f := by
  rw [← IsAssociative.assoc, e.inv_hom_id, IsLeftUnital.id_comp]

end Monoidal.Morphism
