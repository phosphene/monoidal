import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Naturality

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.NatTrans.Horizontal (Horizontal Composition and Whiskering / Godement Calculus)

## Conceptual Genealogy
In Roger Godement’s 1958 landmark work *Topologie algébrique et théorie des faisceaux* (Appendix:
Foncteurs et transformations naturelles), and further codified by Mac Lane (1971, Chapter II, §5),
natural transformations enjoy a second composition law: **horizontal composition**.

Given functors and natural transformations:
```text
         F                  H
     C ─────> D         D ─────> E
       │ α │              │ β │
       v   v              v   v
         G                  K
```
The horizontal composition $\alpha \star \beta : (F \ggg H) \implies (G \ggg K)$ has components at $X \in C$
given by the diagonal of the commuting Godement square in $E$:
```text
        H(F(X)) ──── β_{F(X)} ───> K(F(X))
           │                          │
        H(α_X)                     K(α_X)
           │                          │
           v                          v
        H(G(X)) ──── β_{G(X)} ───> K(G(X))
```
Commutativity of this square (which is the naturality of $\beta$ evaluated on the arrow $\alpha_X$)
guarantees that:
$$(\alpha \star \beta)_X = H(\alpha_X) \gg \beta_{G(X)} = \beta_{F(X)} \gg K(\alpha_X)$$

This operation is the engine behind 2-category theory, monoidal functoriality, and string diagrams.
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

infixr:75 " ⊛ " => hcomp

/-- Godement commutativity identity: both paths around the Godement square coincide. -/
theorem godement_square {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    {F G : C ⥤ D} {H K : D ⥤ E} (α : F ⟹ G) (β : H ⟹ K) (X : C) :
    H.map (α.app X) ≫ β.app (G.obj X) = β.app (F.obj X) ≫ K.map (α.app X) := by
  exact β.naturality (α.app X)

end Monoidal.NatTrans
