import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Limit.Wedge
import Monoidal.Limit.End
import Monoidal.Limit.DoubleEndingWedge
import Monoidal.Limit.ParamEnd
import Monoidal.Limit.FubiniWedges

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Limit.Fubini (Mac Lane's Categorical Fubini Theorem, CWM IX.8)

Proves:
1. `iteratedEndIsoDoubleEnd`: `∫_p (∫_c S(p, c; p, c)) ≅ ∫_{(p, c)} S(p, c; p, c)`.
2. `swapBifunctor` & `doubleEndSwapIso`: Variable-exchange isomorphism `∫_{(p, c)} S ≅ ∫_{(c, p)} S_swap`.
-/

namespace Monoidal.Limit

open Monoidal Monoidal.Primitive Monoidal.Morphism Monoidal.Functor Monoidal.Product

/-- **Mac Lane's Categorical Fubini Isomorphism (CWM IX.8):**
    `∫_p (∫_c S(p, c; p, c)) ≅ ∫_{(p, c)} S(p, c; p, c)`. -/
def iteratedEndIsoDoubleEnd {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X}
    (inner : ∀ (p₁ : Pᵒᵖ) (p₂ : P), EndOf (sliceC S p₁ p₂))
    (iterE : EndOf (innerEndFunctor S inner))
    (dblE : DoubleEndOf S) : Iso X iterE.pt dblE.pt where
  hom := dblE.isEnd.lift (iterToDoubleWedge inner iterE.wedge)
  inv := iterE.isEnd.lift (doubleToIterWedge inner dblE.wedge)
  hom_inv_id := by
    have hId : 𝟙 iterE.pt = iterE.isEnd.lift iterE.wedge :=
      iterE.isEnd.uniq iterE.wedge (𝟙 iterE.pt) fun p => IsLeftUnital.id_comp _
    rw [hId]; apply iterE.isEnd.uniq; intro p
    rw [IsAssociative.assoc, iterE.isEnd.lift_comm]
    let ip : iterE.pt ⟶ (inner (op p) p).pt := iterE.wedge.app p
    let wP : EndingWedge (sliceC S (op p) p) iterE.pt := {
      app := fun c => ip ≫ (inner (op p) p).wedge.app c
      wedge_condition := fun {_ _} g => by
        rw [IsAssociative.assoc, (inner (op p) p).wedge.wedge_condition g, ← IsAssociative.assoc]
    }
    let dToI : dblE.pt ⟶ (inner (op p) p).pt := (doubleToIterWedge inner dblE.wedge).app p
    have h1 : (dblE.isEnd.lift (iterToDoubleWedge inner iterE.wedge) ≫ dToI) =
        (inner (op p) p).isEnd.lift wP := by
      apply (inner (op p) p).isEnd.uniq; intro c
      rw [IsAssociative.assoc]
      have hLift : dToI ≫ (inner (op p) p).wedge.app c = dblE.wedge.app p c :=
        (inner (op p) p).isEnd.lift_comm _ c
      rw [hLift]; exact dblE.isEnd.lift_comm (iterToDoubleWedge inner iterE.wedge) p c
    exact h1.trans ((inner (op p) p).isEnd.uniq wP ip fun _ => rfl).symm
  inv_hom_id := by
    have hId : 𝟙 dblE.pt = dblE.isEnd.lift dblE.wedge :=
      dblE.isEnd.uniq dblE.wedge (𝟙 dblE.pt) fun _ _ => IsLeftUnital.id_comp _
    rw [hId]; apply dblE.isEnd.uniq; intro p c
    rw [IsAssociative.assoc, dblE.isEnd.lift_comm]
    let ip : iterE.pt ⟶ (inner (op p) p).pt := iterE.wedge.app p
    let lft : dblE.pt ⟶ iterE.pt := iterE.isEnd.lift (doubleToIterWedge inner dblE.wedge)
    change lft ≫ (ip ≫ (inner (op p) p).wedge.app c) = dblE.wedge.app p c
    rw [← IsAssociative.assoc]
    have hOuter : lft ≫ ip = (doubleToIterWedge inner dblE.wedge).app p := iterE.isEnd.lift_comm _ p
    exact (congrArg (· ≫ (inner (op p) p).wedge.app c) hOuter).trans ((inner (op p) p).isEnd.lift_comm _ c)

/-- Swaps variables `(P × C)` to `(C × P)` in a bifunctor `S : ((P × C)ᵒᵖ × (P × C)) ⥤ X`. -/
def swapBifunctor {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X) :
    ((C × P)ᵒᵖ × (C × P)) ⥤ X where
  obj x := S.obj (op (x.1.unop.2, x.1.unop.1), (x.2.2, x.2.1))
  map f := S.map (pairHom f.fst.unopHom.snd f.fst.unopHom.fst f.snd.snd f.snd.fst)
  map_id _ := S.map_id _
  map_comp f g := S.map_comp (pairHom f.fst.unopHom.snd f.fst.unopHom.fst f.snd.snd f.snd.fst)
                             (pairHom g.fst.unopHom.snd g.fst.unopHom.fst g.snd.snd g.snd.fst)

/-- **Fubini Variable-Swap Isomorphism:** `∫_{(p, c)} S(p, c) ≅ ∫_{(c, p)} S_swap(c, p)`. -/
def doubleEndSwapIso {P : Type u₁} [Category.{v₁} P] {C : Type u₂} [Category.{v₂} C]
    {X : Type u₃} [Category.{v₃} X] {S : ((P × C)ᵒᵖ × (P × C)) ⥤ X}
    (E₁ : DoubleEndOf S) (E₂ : DoubleEndOf (swapBifunctor S)) : Iso X E₁.pt E₂.pt where
  hom := E₂.isEnd.lift { app := fun c p => E₁.wedge.app p c
                         wedge_condition := fun g f => E₁.wedge.wedge_condition f g }
  inv := E₁.isEnd.lift { app := fun p c => E₂.wedge.app c p
                         wedge_condition := fun f g => E₂.wedge.wedge_condition g f }
  hom_inv_id := by
    have hId : 𝟙 E₁.pt = E₁.isEnd.lift E₁.wedge := E₁.isEnd.uniq E₁.wedge (𝟙 E₁.pt) fun _ _ => IsLeftUnital.id_comp _
    rw [hId]; apply E₁.isEnd.uniq; intro p c; rw [IsAssociative.assoc, E₁.isEnd.lift_comm]; exact E₂.isEnd.lift_comm _ c p
  inv_hom_id := by
    have hId : 𝟙 E₂.pt = E₂.isEnd.lift E₂.wedge := E₂.isEnd.uniq E₂.wedge (𝟙 E₂.pt) fun _ _ => IsLeftUnital.id_comp _
    rw [hId]; apply E₂.isEnd.uniq; intro c p; rw [IsAssociative.assoc, E₂.isEnd.lift_comm]; exact E₁.isEnd.lift_comm _ p c

end Monoidal.Limit
