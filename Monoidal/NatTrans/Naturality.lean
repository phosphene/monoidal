import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Components

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.NatTrans.Naturality (Naturality Squares and Full Natural Transformations)

## Conceptual Genealogy
In §13 of Eilenberg & Mac Lane (1945), a transformation $\tau$ between two functors $F, G : C \to D$
is defined as *natural* if for every arrow $f : X \to Y$ in $C$, the square in $D$ commutes:
```text
          F(X) ──── F(f) ────> F(Y)
            │                    │
          τ_X                  τ_Y
            │                    │
            v                    v
          G(X) ──── G(f) ────> G(Y)
```
Formally, in diagrammatic composition order ($f \gg g$):
$$F(f) \gg \tau_Y = \tau_X \gg G(f)$$

Mac Lane later synthesized this in *Categories for the Working Mathematician* (1971, Chapter I, §4)
as the hallmark of "mathematics without coordinates": a morphism of functors that is
compatible with the internal directed structure of the domain category.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- The property that an assignment of components forms a commutative naturality square
for every morphism in the domain category. -/
class IsNatural {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {F G : C ⥤ D} (α : Components F G) : Prop where
  naturality : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ α.app Y = α.app X ≫ G.map f

/-- A full natural transformation between functors `F, G : C ⥤ D` as defined by Eilenberg & Mac Lane (1945). -/
structure NatTrans {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (F G : C ⥤ D) extends Components F G where
  naturality : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ app Y = app X ≫ G.map f

scoped infixr:25 " ⟹ " => NatTrans

instance {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {F G : C ⥤ D} (α : F ⟹ G) : IsNatural α.toComponents where
  naturality := α.naturality

/-- Extensionality principle: two natural transformations with identical component arrows are equal. -/
@[ext]
theorem NatTrans.ext {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {F G : C ⥤ D} (α β : F ⟹ G) (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α with | mk c1 n1 =>
  cases β with | mk c2 n2 =>
  cases c1 with | mk a1 =>
  cases c2 with | mk a2 =>
  have : a1 = a2 := funext h
  subst this
  rfl

/-- The identity natural transformation on any functor `F : C ⥤ D`. -/
def id {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsUnital.{v₂} D]
    (F : C ⥤ D) : F ⟹ F where
  app X := 𝟙 (F.obj X)
  naturality f := by
    rw [IsLeftUnital.id_comp, IsRightUnital.comp_id]

end Monoidal.NatTrans
