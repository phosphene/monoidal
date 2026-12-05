import Monoidal.Primitive
import Monoidal.Functor

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Product.Basic (Product Categories and Pair Morphisms)

## Conceptual Genealogy
In §2 of Eilenberg & Mac Lane (1945), *General Theory of Natural Equivalences*,
the product category $C \times D$ of two categories is introduced as the categorical
counterpart to the Cartesian product of sets:
- **Objects:** Ordered pairs $(X, Y)$ with $X \in \text{Obj}(C)$ and $Y \in \text{Obj}(D)$.
- **Morphisms:** Ordered pairs of arrows $(f, g) \in \text{Hom}_C(X, X') \times \text{Hom}_D(Y, Y')$.
- **Composition:** Componentwise composition:
  $$(f, g) \gg (f', g') := (f \gg f', \; g \gg g')$$
- **Identities:** Pair of identities: $\mathbb{1}_{(X, Y)} := (\mathbb{1}_X, \mathbb{1}_Y)$.

Saunders Mac Lane codified this in *Categories for the Working Mathematician* (1971, Chapter II, §3),
establishing that a functor of two variables (a bifunctor) is simply an ordinary functor
whose domain is a product category:
  $$F : C \times D \⥤ E$$

In keeping with Phosphene atomic modularity, this file constructs the product structure
on primitives: product Quiver, product HasId, product HasComp, product IsAssociative,
and product IsUnital.
-/

namespace Monoidal.Product

open Monoidal.Primitive
open Monoidal.Functor

/-- The morphism type in a product category: a pair of morphisms in C and D. -/
structure ProdHom (C : Type u₁) [Quiver.{v₁} C] (D : Type u₂) [Quiver.{v₂} D] (X X' : C × D) : Type (max v₁ v₂) where
  fst : X.1 ⟶ X'.1
  snd : X.2 ⟶ X'.2

instance (C : Type u₁) [Quiver.{v₁} C] (D : Type u₂) [Quiver.{v₂} D] :
    Quiver.{max v₁ v₂} (C × D) where
  Hom X Y := ProdHom C D X Y

instance (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] :
    HasId.{max v₁ v₂} (C × D) where
  id X := ⟨𝟙 X.1, 𝟙 X.2⟩

instance (C : Type u₁) [Quiver.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasComp.{v₂} D] :
    HasComp.{max v₁ v₂} (C × D) where
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd⟩

instance (C : Type u₁) [Quiver.{v₁} C] [HasComp.{v₁} C] [IsAssociative.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D] :
    IsAssociative.{max v₁ v₂} (C × D) where
  assoc f g h := by
    cases f; cases g; cases h
    dsimp [HasComp.comp]
    congr 1
    · exact IsAssociative.assoc _ _ _
    · exact IsAssociative.assoc _ _ _

instance (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C] [IsLeftUnital.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsLeftUnital.{v₂} D] :
    IsLeftUnital.{max v₁ v₂} (C × D) where
  id_comp f := by
    cases f
    dsimp [HasId.id, HasComp.comp]
    congr 1
    · exact IsLeftUnital.id_comp _
    · exact IsLeftUnital.id_comp _

instance (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C] [IsRightUnital.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsRightUnital.{v₂} D] :
    IsRightUnital.{max v₁ v₂} (C × D) where
  comp_id f := by
    cases f
    dsimp [HasId.id, HasComp.comp]
    congr 1
    · exact IsRightUnital.comp_id _
    · exact IsRightUnital.comp_id _

instance (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C] [IsUnital.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsUnital.{v₂} D] :
    IsUnital.{max v₁ v₂} (C × D) where

instance (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Category.{max v₁ v₂} (C × D) where

/-- Canonical left projection functor π₁ : C × D ⥤ C. -/
def fstFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    (C × D) ⥤ C where
  obj X := X.1
  map f := f.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical right projection functor π₂ : C × D ⥤ D. -/
def sndFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    (C × D) ⥤ D where
  obj X := X.2
  map f := f.snd
  map_id _ := rfl
  map_comp _ _ := rfl

end Monoidal.Product
