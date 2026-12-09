import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Naturality

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.NatTrans.Horizontal (Horizontal Composition & Godement Square)

## Conceptual Genealogy
Roger Godement (1958) & Saunders Mac Lane (1971, Chapter II, §5).
Horizontal composition $\alpha \star \beta : (F \ggg H) \implies (G \ggg K)$ and Godement square.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- Horizontal composition of natural transformations `α : F ⟹ G` and `β : H ⟹ K`. -/
def hcomp {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E] [IsAssociative.{v₃} E]
    {F G : C ⥤ D} {H K : D ⥤ E} (α : F ⟹ G) (β : H ⟹ K) : (F ⋙ H) ⟹ (G ⋙ K) where
  app X := H.map (α.app X) ≫ β.app (G.obj X)
  naturality {X Y} f := by
    dsimp [Functor.comp]
    rw [← IsAssociative.assoc]
    rw [← H.map_comp]
    rw [α.naturality f]
    rw [H.map_comp]
    rw [IsAssociative.assoc]
    rw [β.naturality (G.map f)]
    rw [← IsAssociative.assoc]

scoped infixr:75 " ⊛ " => hcomp

/-- Godement commutativity identity: both paths around the Godement square coincide. -/
theorem godement_square {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    {F G : C ⥤ D} {H K : D ⥤ E} (α : F ⟹ G) (β : H ⟹ K) (X : C) :
    H.map (α.app X) ≫ β.app (G.obj X) = β.app (F.obj X) ≫ K.map (α.app X) := by
  exact β.naturality (α.app X)

end Monoidal.NatTrans
