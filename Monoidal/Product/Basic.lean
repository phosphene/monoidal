import Monoidal.Primitive

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Product.Basic (Product Category Structure)

## Conceptual Genealogy
Saunders Mac Lane (1971, *CWM*, Chapter II, §3).
Product category $C \times D$: objects are pairs $(X, Y)$, morphisms are pairs $(f, g)$.
-/

namespace Monoidal.Product

open Monoidal.Primitive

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

end Monoidal.Product
