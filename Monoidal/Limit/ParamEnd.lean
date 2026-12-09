import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge
import Monoidal.Limit.End
import Monoidal.Limit.NaturalTransformationEnd
import Monoidal.Tactics.Category

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.ParamEnd (Ends with Parameters — Mac Lane CWM IX.7)

Defines the typed `pairHom` constructor for `(P × C)ᵒᵖ × (P × C)` and constructs the
parametric end bifunctor `innerEndFunctor S inner : (Pᵒᵖ × P) ⥤ X` (`(p₁, p₂) ↦ ∫_c S(p₁, c; p₂, c)`).
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open scoped Monoidal.Tactics.Category

/-- Cleanly typed morphism in `(P × C)ᵒᵖ × (P × C)`. -/
def pairHom {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {p₁ p₁' p₂ p₂' : P} {c₁ c₁' c₂ c₂' : C}
    (fp1 : p₁' ⟶ p₁) (fc1 : c₁' ⟶ c₁) (fp2 : p₂ ⟶ p₂') (fc2 : c₂ ⟶ c₂') :
    ((op (p₁, c₁), (p₂, c₂)) : (P × C)ᵒᵖ × (P × C)) ⟶ (op (p₁', c₁'), (p₂', c₂')) :=
  ⟨⟨⟨fp1, fc1⟩⟩, ⟨fp2, fc2⟩⟩

theorem pairHom_id {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    (p₁ p₂ : P) (c₁ c₂ : C) :
    pairHom (𝟙 p₁) (𝟙 c₁) (𝟙 p₂) (𝟙 c₂) = 𝟙 ((op (p₁, c₁), (p₂, c₂)) : (P × C)ᵒᵖ × (P × C)) := rfl

theorem pairHom_comp {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {p₁ p₁' p₁'' p₂ p₂' p₂'' : P} {c₁ c₁' c₁'' c₂ c₂' c₂'' : C}
    (fp1 : p₁' ⟶ p₁) (fc1 : c₁' ⟶ c₁) (fp2 : p₂ ⟶ p₂') (fc2 : c₂ ⟶ c₂')
    (gp1 : p₁'' ⟶ p₁') (gc1 : c₁'' ⟶ c₁') (gp2 : p₂' ⟶ p₂'') (gc2 : c₂' ⟶ c₂'') :
    pairHom fp1 fc1 fp2 fc2 ≫ pairHom gp1 gc1 gp2 gc2 =
    pairHom (gp1 ≫ fp1) (gc1 ≫ fc1) (fp2 ≫ gp2) (fc2 ≫ gc2) := rfl

/-- Partial bifunctor `Cᵒᵖ × C ⥤ X` obtained by fixing `(p₁, p₂) : Pᵒᵖ × P`. -/
def sliceC {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X)
    (p₁ : Pᵒᵖ) (p₂ : P) : (Cᵒᵖ × C) ⥤ X where
  obj cc := S.obj (op (p₁.unop, cc.1.unop), (p₂, cc.2))
  map f := S.map (pairHom (𝟙 p₁.unop) f.fst.unopHom (𝟙 p₂) f.snd)
  map_id cc := S.map_id (op (p₁.unop, cc.1.unop), (p₂, cc.2))
  map_comp f g := by
    rw [← S.map_comp, pairHom_comp]
    change S.map (pairHom (𝟙 p₁.unop) (g.fst.unopHom ≫ f.fst.unopHom) (𝟙 p₂) (f.snd ≫ g.snd)) =
      S.map (pairHom (𝟙 p₁.unop ≫ 𝟙 p₁.unop) (g.fst.unopHom ≫ f.fst.unopHom) (𝟙 p₂ ≫ 𝟙 p₂) (f.snd ≫ g.snd))
    cat_assoc

/-- Natural transformation `sliceC S p₁ p₂ ⟹ sliceC S p₁' p₂'` induced by `f : (p₁, p₂) ⟶ (p₁', p₂')`. -/
def sliceCMap {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X)
    {p₁ p₁' : Pᵒᵖ} {p₂ p₂' : P} (f : (p₁, p₂) ⟶ (p₁', p₂')) :
    sliceC S p₁ p₂ ⟹ sliceC S p₁' p₂' where
  app cc := S.map (pairHom f.fst.unopHom (𝟙 cc.1.unop) f.snd (𝟙 cc.2))
  naturality g := by
    dsimp [sliceC]; rw [← S.map_comp, ← S.map_comp, pairHom_comp, pairHom_comp]; cat_assoc

/-- Parametric end bifunctor `(Pᵒᵖ × P) ⥤ X` sending `(p₁, p₂) ↦ ∫_c S(p₁, c; p₂, c)`. -/
def innerEndFunctor {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X)
    (inner : ∀ (p₁ : Pᵒᵖ) (p₂ : P), EndOf (sliceC S p₁ p₂)) : (Pᵒᵖ × P) ⥤ X where
  obj pp := (inner pp.1 pp.2).pt
  map {pp qq} f := mapEnd (inner pp.1 pp.2) (inner qq.1 qq.2) (sliceCMap S f)
  map_id pp := by
    symm; apply mapEnd_uniq; intro c
    have hM : S.map (pairHom (𝟙 pp.1.unop) (𝟙 c) (𝟙 pp.2) (𝟙 c)) = 𝟙 _ := S.map_id _
    let hW := (inner pp.1 pp.2).wedge.app c
    exact (IsLeftUnital.id_comp hW).trans ((IsRightUnital.comp_id hW).symm.trans (congrArg (hW ≫ ·) hM.symm))
  map_comp {pp qq rr} f g := by
    symm; apply mapEnd_uniq; intro c
    rw [IsAssociative.assoc, mapEnd_comm, ← IsAssociative.assoc, mapEnd_comm, IsAssociative.assoc]
    have hC : S.map (pairHom f.fst.unopHom (𝟙 c) f.snd (𝟙 c)) ≫
        S.map (pairHom g.fst.unopHom (𝟙 c) g.snd (𝟙 c)) =
        S.map (pairHom (g.fst.unopHom ≫ f.fst.unopHom) (𝟙 c) (f.snd ≫ g.snd) (𝟙 c)) := by
      rw [← S.map_comp, pairHom_comp]; congr 1; cat_assoc
    exact congrArg ((inner pp.1 pp.2).wedge.app c ≫ ·) hC

end Monoidal.Limit
