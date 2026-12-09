import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Naturality

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.NatTrans.Whiskering (Whiskering of Natural Transformations)

## Conceptual Genealogy
Roger Godement (1958) & Saunders Mac Lane (1971, Chapter II, §5).
Left whiskering ($H \circ \alpha$) and right whiskering ($\beta \circ F$).
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- Left whiskering: applying a functor `H : D ⥤ E` after a natural transformation `α : F ⟹ G`. -/
def whiskerLeft {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    {F G : C ⥤ D} (α : F ⟹ G) (H : D ⥤ E) : (F ⋙ H) ⟹ (G ⋙ H) where
  app X := H.map (α.app X)
  naturality {X Y} f := by
    dsimp [Functor.comp]
    rw [← H.map_comp, α.naturality f, H.map_comp]

/-- Right whiskering: applying a natural transformation `β : H ⟹ K` after a functor `F : C ⥤ D`. -/
def whiskerRight {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    {H K : D ⥤ E} (F : C ⥤ D) (β : H ⟹ K) : (F ⋙ H) ⟹ (F ⋙ K) where
  app X := β.app (F.obj X)
  naturality {X Y} f := by
    dsimp [Functor.comp]
    exact β.naturality (F.map f)

end Monoidal.NatTrans
