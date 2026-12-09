import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit.Wedge
import Monoidal.Model.TypeCart.Core

universe v u

/-!
# Monoidal.Return.NatTransEnd (Mac Lane IX.5 Prop. 1: `Nat(F, G) ≃ ∫_c Hom(Fc, Gc)`)

Establishes the explicit computable bijection between natural transformations `F ⟹ G`
(for `F G : C ⥤ TypeObj`) and ending wedges into the Hom-profunctor `homProfunctor F G`
from the terminal object `⟨PUnit⟩`.
-/

namespace Monoidal.Return

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open Monoidal.Limit
open Monoidal.Model.TypeCart

/-- The Hom-profunctor `(Cᵒᵖ × C) ⥤ TypeObj` sending `(op a, b) ↦ (F a → G b)`. -/
def homProfunctor {C : Type u} [Category.{v} C] (F G : C ⥤ TypeObj.{u}) :
    (Cᵒᵖ × C) ⥤ TypeObj.{u} where
  obj ab := ⟨F.obj ab.1.unop → G.obj ab.2⟩
  map f := fun h x => G.map f.snd (h (F.map f.fst.unopHom x))
  map_id ab := by
    funext h x
    change G.map (𝟙 ab.2) (h (F.map (𝟙 ab.1.unop) x)) = h x
    rw [F.map_id, G.map_id]; rfl
  map_comp f g := by
    funext h x
    change G.map (f.snd ≫ g.snd) (h (F.map (g.fst.unopHom ≫ f.fst.unopHom) x)) =
      G.map g.snd (G.map f.snd (h (F.map f.fst.unopHom (F.map g.fst.unopHom x))))
    rw [F.map_comp, G.map_comp]; rfl

/-- Converts a natural transformation `α : F ⟹ G` into an ending wedge into `homProfunctor F G`. -/
def natTransToWedge {C : Type u} [Category.{v} C] {F G : C ⥤ TypeObj.{u}}
    (α : F ⟹ G) : EndingWedge (homProfunctor F G) ⟨PUnit⟩ where
  app c := fun _ => α.app c
  wedge_condition {b c} f := by
    funext _ x
    change G.map f (α.app b (F.map (𝟙 b) x)) = G.map (𝟙 c) (α.app c (F.map f x))
    rw [F.map_id, G.map_id]
    exact (congrFun (α.naturality f) x).symm

/-- Converts an ending wedge from `⟨PUnit⟩` into `homProfunctor F G` back into `F ⟹ G`. -/
def wedgeToNatTrans {C : Type u} [Category.{v} C] {F G : C ⥤ TypeObj.{u}}
    (w : EndingWedge (homProfunctor F G) ⟨PUnit⟩) : F ⟹ G where
  app c := w.app c .unit
  naturality {b c} f := by
    funext x
    have h : G.map f (w.app b .unit (F.map (𝟙 b) x)) = G.map (𝟙 c) (w.app c .unit (F.map f x)) :=
      congrFun (congrFun (w.wedge_condition f) .unit) x
    have hF : F.map (𝟙 b) x = x := congrFun (F.map_id b) x
    have hG : G.map (𝟙 c) (w.app c .unit (F.map f x)) = w.app c .unit (F.map f x) :=
      congrFun (G.map_id c) _
    exact hG.symm.trans (h.symm.trans (congrArg (fun y => G.map f (w.app b .unit y)) hF))

theorem natTrans_wedge_roundtrip {C : Type u} [Category.{v} C] {F G : C ⥤ TypeObj.{u}}
    (α : F ⟹ G) : wedgeToNatTrans (natTransToWedge α) = α := rfl

theorem wedge_natTrans_roundtrip {C : Type u} [Category.{v} C] {F G : C ⥤ TypeObj.{u}}
    (w : EndingWedge (homProfunctor F G) ⟨PUnit⟩) : natTransToWedge (wedgeToNatTrans w) = w := by
  cases w; rfl

end Monoidal.Return
