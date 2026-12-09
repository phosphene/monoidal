import Monoidal.Primitive
import Monoidal.Limit.Wedge
import Monoidal.Limit.End
import Monoidal.Limit.DoubleEndingWedge
import Monoidal.Limit.ParamEnd
import Monoidal.Tactics.Category

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.FubiniWedges (Double-Wedge / Iterated-Wedge Equivalence)

Constructs the mutually inverse wedge maps `doubleToIterWedge` and `iterToDoubleWedge`
between double wedges into `S` and outer wedges into `innerEndFunctor S inner`.
-/

namespace Monoidal.Limit

open Monoidal Monoidal.Primitive Monoidal.Functor Monoidal.Product
open scoped Monoidal.Tactics.Category

/-- Converts a double ending wedge `w` into an outer ending wedge into `innerEndFunctor S inner`. -/
def doubleToIterWedge {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X}
    (inner : ∀ (p₁ : Pᵒᵖ) (p₂ : P), EndOf (sliceC S p₁ p₂))
    {e : X} (w : DoubleEndingWedge S e) : EndingWedge (innerEndFunctor S inner) e where
  app p := (inner (op p) p).isEnd.lift {
    app := fun c => w.app p c
    wedge_condition := fun {_ _} g => w.wedge_condition (𝟙 p) g
  }
  wedge_condition {p p'} f := by
    let wAt (q : P) : EndingWedge (sliceC S (op q) q) e :=
      { app := fun c => w.app q c, wedge_condition := fun {_ _} g => w.wedge_condition (𝟙 q) g }
    let targetWedge : EndingWedge (sliceC S (op p) p') e := {
      app := fun c => w.app p c ≫ S.map (pairHom (𝟙 p) (𝟙 c) f (𝟙 c))
      wedge_condition := fun {b c} g => by
        change (w.app p b ≫ S.map (pairHom (𝟙 p) (𝟙 b) f (𝟙 b))) ≫ S.map (pairHom (𝟙 p) (𝟙 b) (𝟙 p') g) =
          (w.app p c ≫ S.map (pairHom (𝟙 p) (𝟙 c) f (𝟙 c))) ≫ S.map (pairHom (𝟙 p) g (𝟙 p') (𝟙 c))
        rw [IsAssociative.assoc, IsAssociative.assoc, ← S.map_comp, ← S.map_comp, pairHom_comp, pairHom_comp]
        have h1 : pairHom (𝟙 p ≫ 𝟙 p) (𝟙 b ≫ 𝟙 b) (f ≫ 𝟙 p') (𝟙 b ≫ g) =
            pairHom (𝟙 p) (𝟙 b) (𝟙 p) g ≫ pairHom (𝟙 p) (𝟙 b) f (𝟙 c) := by rw [pairHom_comp]; cat_assoc
        have h2 : pairHom (𝟙 p ≫ 𝟙 p) (g ≫ 𝟙 c) (f ≫ 𝟙 p') (𝟙 c ≫ 𝟙 c) =
            pairHom (𝟙 p) g (𝟙 p) (𝟙 c) ≫ pairHom (𝟙 p) (𝟙 b) f (𝟙 c) := by rw [pairHom_comp]; cat_assoc
        rw [h1, h2, S.map_comp, S.map_comp, ← IsAssociative.assoc, ← IsAssociative.assoc]
        exact congrArg (· ≫ S.map (pairHom (𝟙 p) (𝟙 b) f (𝟙 c))) (w.wedge_condition (𝟙 p) g)
    }
    have hL : ((inner (op p) p).isEnd.lift (wAt p) ≫ (innerEndFunctor S inner).map (endingRightLeg p f)) =
        (inner (op p) p').isEnd.lift targetWedge := by
      apply (inner (op p) p').isEnd.uniq; intro c; dsimp [innerEndFunctor, sliceCMap]
      rw [IsAssociative.assoc, mapEnd_comm, ← IsAssociative.assoc, (inner (op p) p).isEnd.lift_comm]; rfl
    have hR : ((inner (op p') p').isEnd.lift (wAt p') ≫ (innerEndFunctor S inner).map (endingLeftLeg p' f)) =
        (inner (op p) p').isEnd.lift targetWedge := by
      apply (inner (op p) p').isEnd.uniq; intro c; dsimp [innerEndFunctor, sliceCMap]
      rw [IsAssociative.assoc, mapEnd_comm, ← IsAssociative.assoc, (inner (op p') p').isEnd.lift_comm]
      exact (w.wedge_condition f (𝟙 c)).symm
    exact hL.trans hR.symm

/-- Converts an outer ending wedge into `innerEndFunctor S inner` back into a double ending wedge. -/
def iterToDoubleWedge {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X}
    (inner : ∀ (p₁ : Pᵒᵖ) (p₂ : P), EndOf (sliceC S p₁ p₂))
    {e : X} (w : EndingWedge (innerEndFunctor S inner) e) : DoubleEndingWedge S e where
  app p c := w.app p ≫ (inner (op p) p).wedge.app c
  wedge_condition {p p' c c'} f g := by
    let wp : e ⟶ (inner (op p) p).pt := w.app p
    let wp' : e ⟶ (inner (op p') p').pt := w.app p'
    let ic : (inner (op p) p).pt ⟶ S.obj (op (p, c), (p, c)) := (inner (op p) p).wedge.app c
    let ic' : (inner (op p) p).pt ⟶ S.obj (op (p, c'), (p, c')) := (inner (op p) p).wedge.app c'
    let ic'' : (inner (op p') p').pt ⟶ S.obj (op (p', c'), (p', c')) := (inner (op p') p').wedge.app c'
    have hP : wp ≫ ic' ≫ S.map (pairHom (𝟙 p) (𝟙 c') f (𝟙 c')) =
        wp' ≫ ic'' ≫ S.map (pairHom f (𝟙 c') (𝟙 p') (𝟙 c')) := by
      have h0 := congrArg (fun k => k ≫ (inner (op p) p').wedge.app c') (w.wedge_condition f)
      dsimp [innerEndFunctor] at h0
      rw [IsAssociative.assoc, mapEnd_comm, IsAssociative.assoc, mapEnd_comm] at h0; exact h0
    have hC : ic ≫ S.map (pairHom (𝟙 p) (𝟙 c) (𝟙 p) g) =
        ic' ≫ S.map (pairHom (𝟙 p) g (𝟙 p) (𝟙 c')) := (inner (op p) p).wedge.wedge_condition g
    have hR : endingRightLeg (p, c) (⟨f, g⟩ : ProdHom P C (p, c) (p', c')) =
        pairHom (𝟙 p) (𝟙 c) (𝟙 p) g ≫ pairHom (𝟙 p) (𝟙 c) f (𝟙 c') := by rw [pairHom_comp]; cat_assoc; rfl
    have hMid : pairHom (𝟙 p) g (𝟙 p) (𝟙 c') ≫ pairHom (𝟙 p) (𝟙 c) f (𝟙 c') =
        pairHom (𝟙 p) (𝟙 c') f (𝟙 c') ≫ pairHom (𝟙 p) g (𝟙 p') (𝟙 c') := by rw [pairHom_comp, pairHom_comp]; cat_assoc
    have hEnd : pairHom f (𝟙 c') (𝟙 p') (𝟙 c') ≫ pairHom (𝟙 p) g (𝟙 p') (𝟙 c') =
        endingLeftLeg (p', c') (⟨f, g⟩ : ProdHom P C (p, c) (p', c')) := by rw [pairHom_comp]; cat_assoc; rfl
    calc (wp ≫ ic) ≫ S.map (endingRightLeg (p, c) ⟨f, g⟩)
        = wp ≫ (ic ≫ S.map (pairHom (𝟙 p) (𝟙 c) (𝟙 p) g)) ≫ S.map (pairHom (𝟙 p) (𝟙 c) f (𝟙 c')) := by rw [hR, S.map_comp]; cat_assoc
      _ = wp ≫ ic' ≫ S.map (pairHom (𝟙 p) g (𝟙 p) (𝟙 c') ≫ pairHom (𝟙 p) (𝟙 c) f (𝟙 c')) := by rw [hC, IsAssociative.assoc, ← S.map_comp]
      _ = (wp ≫ ic' ≫ S.map (pairHom (𝟙 p) (𝟙 c') f (𝟙 c'))) ≫ S.map (pairHom (𝟙 p) g (𝟙 p') (𝟙 c')) := by rw [hMid, S.map_comp]; cat_assoc
      _ = (wp' ≫ ic'') ≫ S.map (endingLeftLeg (p', c') ⟨f, g⟩) := by rw [hP, ← hEnd, S.map_comp]; cat_assoc

end Monoidal.Limit
