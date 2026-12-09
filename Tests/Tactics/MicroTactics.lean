import Lean
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence.Tensor
import Monoidal.Ground.Ordinal
import Monoidal.Meta
import Monoidal.Tactics

/-!
# Tests.Tactics.MicroTactics (Layer 4 Micro-Tactic, Deriving & Kernel Expr Tests)

Verifies:
1. Positive execution of `cat_assoc`, `iso_cancel_left`, `iso_cancel_right`, `tensor_norm`, `ord_map_ext`.
2. Opt-in `deriving HomExt` synthesizing predictable `<Struct>.ext` without name capture.
3. Negative `#guard_msgs` diagnostics (`PMA-CAT-001` through `PMA-CAT-004`).
4. Runtime kernel `Expr` verification that `test_iso_cancel_left` directly invokes `Iso.cancel_left`.
-/

namespace Tests.Tactics

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence
open Monoidal.Ground.Ordinal
open Monoidal.Meta
open scoped Monoidal.Tactics.Category
open scoped Monoidal.Tactics.Tensor
open scoped Monoidal.Tactics.Simplicial

/-- Opt-in `deriving HomExt` synthesizes `SampleHom.ext` deterministically. -/
structure SampleHom (n : Nat) where
  val : Nat
  ok : val < n + 1
  deriving HomExt

theorem test_derived_ext {n : Nat} (f g : SampleHom n) (h : f.val = g.val) : f = g :=
  SampleHom.ext h

theorem test_cat_assoc {C : Type u} [Category.{v} C] {W X Y Z : C}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    ((𝟙 W ≫ f) ≫ g) ≫ (h ≫ 𝟙 Z) = f ≫ (g ≫ h) := by
  cat_assoc

theorem test_iso_cancel_left {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C X Y) (f g : Y ⟶ Z) (h : e.hom ≫ f = e.hom ≫ g) : f = g := by
  iso_cancel_left

theorem test_iso_cancel_right {C : Type u} [Category.{v} C] {X Y Z : C}
    (e : Iso C Y Z) (f g : X ⟶ Y) (h : f ≫ e.hom = g ≫ e.hom) : f = g := by
  iso_cancel_right

theorem test_tensor_norm {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    {X Y Z X' Y' Z' : B} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X' ⟶ Y') (k : Y' ⟶ Z') :
    ((𝟙 X ≫ f) ≫ g) ⊗_hom (h ≫ (k ≫ 𝟙 Z')) = (f ⊗_hom h) ≫ (g ⊗_hom k) := by
  tensor_norm

theorem test_ord_map_ext (n : Nat) (f : OrdMap n n) :
    (OrdMap.id n).comp (f.comp (OrdMap.id n)) = f := by
  ord_map_ext

-- Negative diagnostic tests (#guard_msgs)
/-- error: PMA-CAT-001: `iso_cancel_left` expects an equality goal `f = g`, found `True` -/
#guard_msgs in
example : True := by iso_cancel_left

/-- error: PMA-CAT-002: `iso_cancel_left` found no local `e.hom ≫ f = e.hom ≫ g` hypothesis -/
#guard_msgs in
example {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) : f = g := by
  iso_cancel_left

/-- error: PMA-CAT-003: `iso_cancel_right` expects an equality goal `f = g`, found `True` -/
#guard_msgs in
example : True := by iso_cancel_right

/-- error: PMA-CAT-004: `iso_cancel_right` found no local `f ≫ e.hom = g ≫ e.hom` hypothesis -/
#guard_msgs in
example {C : Type u} [Category.{v} C] {X Y : C} (f g : X ⟶ Y) : f = g := by
  iso_cancel_right

/-- Verifies at runtime that `test_iso_cancel_left`'s compiled kernel proof term directly
    invokes `Monoidal.Morphism.Iso.cancel_left`, and that `SampleHom.ext` exists in `env`. -/
def verifyMicroTacticsKernelExpr : IO Unit := do
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← Lean.importModules #[{ module := `Tests.Tactics.MicroTactics }] {}
  let some cinfo := env.find? ``test_iso_cancel_left
    | throw <| IO.userError "[TACTICS FAIL] `test_iso_cancel_left` missing from environment."
  let some val := cinfo.value? (allowOpaque := true)
    | throw <| IO.userError "[TACTICS FAIL] `test_iso_cancel_left` has no kernel proof term."
  let usesCancel := val.getUsedConstants.contains ``Monoidal.Morphism.Iso.cancel_left
  if !usesCancel then
    throw <| IO.userError "[TACTICS FAIL] `test_iso_cancel_left` did not invoke `Iso.cancel_left`."
  if (env.find? ``SampleHom.ext).isNone then
    throw <| IO.userError "[TACTICS FAIL] `deriving HomExt` did not generate `SampleHom.ext`."
  IO.println "  [PASS] Tactics: `iso_cancel_left` kernel Expr verified (`Iso.cancel_left` head) & `deriving HomExt` (`SampleHom.ext`) verified."

end Tests.Tactics
