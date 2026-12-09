import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Naturality

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.NatTrans.Vertical (Vertical Composition of Natural Transformations)

## Conceptual Genealogy
In Eilenberg & Mac Lane (1945, §14) and Mac Lane (1971, Chapter II, §4), natural transformations
between fixed functors $F, G, H : C \to D$ can be composed "vertically":
```text
           F
         │   │
       α │   │
         v   v
           G
         │   │
       β │   │
         v   v
           H
```
The component at $X$ is defined by pointwise composition in $D$:
$$(\alpha \odot \beta)_X := \alpha_X \gg \beta_X$$

When the target category $D$ is associative, vertical composition is associative.
Together with the identity natural transformation, this equips the functor category $[C, D]$
with the structure of a category where objects are functors and morphisms are natural transformations.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- Vertical composition of natural transformations: pointwise composition of components. -/
def vcomp {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D]
    {F G H : C ⥤ D} (α : F ⟹ G) (β : G ⟹ H) : F ⟹ H where
  app X := α.app X ≫ β.app X
  naturality {X Y} f := by
    -- Goal: F.map f ≫ (α.app Y ≫ β.app Y) = (α.app X ≫ β.app X) ≫ H.map f
    rw [← IsAssociative.assoc (F.map f) (α.app Y) (β.app Y)]
    rw [α.naturality f]
    rw [IsAssociative.assoc (α.app X) (G.map f) (β.app Y)]
    rw [β.naturality f]
    rw [← IsAssociative.assoc (α.app X) (β.app X) (H.map f)]

scoped infixr:80 " ⊟ " => vcomp

/-- Associativity of vertical composition. -/
theorem vcomp_assoc {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D]
    {F G H K : C ⥤ D} (α : F ⟹ G) (β : G ⟹ H) (γ : H ⟹ K) :
    (α ⊟ β) ⊟ γ = α ⊟ (β ⊟ γ) := by
  ext X
  exact IsAssociative.assoc _ _ _

/-- Left identity of vertical composition. -/
theorem vcomp_id {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D] [IsUnital.{v₂} D]
    {F G : C ⥤ D} (α : F ⟹ G) :
    id F ⊟ α = α := by
  ext X
  exact IsLeftUnital.id_comp _

/-- Right identity of vertical composition. -/
theorem id_vcomp {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D] [IsUnital.{v₂} D]
    {F G : C ⥤ D} (α : F ⟹ G) :
    α ⊟ id G = α := by
  ext X
  exact IsRightUnital.comp_id _

end Monoidal.NatTrans
