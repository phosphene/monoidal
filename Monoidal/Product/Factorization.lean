import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product.Basic
import Monoidal.Product.Bifunctor

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Product.Factorization (Bifunctor Factorization Theorems)

## Conceptual Genealogy
Saunders Mac Lane (*CWM* 1971, Chapter II, §3).
Decomposition of $B(f, g)$ into $B(f, \mathbb{1}) \gg B(\mathbb{1}, g)$ and $B(\mathbb{1}, g) \gg B(f, \mathbb{1})$.
-/

namespace Monoidal.Product

open Monoidal.Primitive
open Monoidal.Functor

/-- Mac Lane's Bifunctor decomposition theorem (CWM II.3):
Evaluation of B(f, g) factors as B(f, 𝟙) ≫ B(𝟙, g) and as B(𝟙, g) ≫ B(f, 𝟙). -/
theorem bifunctor_factorization {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (B : Bifunctor C D E) {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') :
    B.map (show (X, Y) ⟶ (X', Y') from ⟨f, g⟩) =
      B.map (show (X, Y) ⟶ (X', Y) from ⟨f, 𝟙 Y⟩) ≫
      B.map (show (X', Y) ⟶ (X', Y') from ⟨𝟙 X', g⟩) := by
  have h_comp : (show (X, Y) ⟶ (X', Y') from ⟨f, g⟩) =
      (show (X, Y) ⟶ (X', Y) from ⟨f, 𝟙 Y⟩) ≫ (show (X', Y) ⟶ (X', Y') from ⟨𝟙 X', g⟩) := by
    dsimp [HasComp.comp]
    congr 1
    · exact (IsRightUnital.comp_id f).symm
    · exact (IsLeftUnital.id_comp g).symm
  rw [h_comp, B.map_comp]

theorem bifunctor_factorization_alt {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E]
    (B : Bifunctor C D E) {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') :
    B.map (show (X, Y) ⟶ (X', Y') from ⟨f, g⟩) =
      B.map (show (X, Y) ⟶ (X, Y') from ⟨𝟙 X, g⟩) ≫
      B.map (show (X, Y') ⟶ (X', Y') from ⟨f, 𝟙 Y'⟩) := by
  have h_comp : (show (X, Y) ⟶ (X', Y') from ⟨f, g⟩) =
      (show (X, Y) ⟶ (X, Y') from ⟨𝟙 X, g⟩) ≫ (show (X, Y') ⟶ (X', Y') from ⟨f, 𝟙 Y'⟩) := by
    dsimp [HasComp.comp]
    congr 1
    · exact (IsLeftUnital.id_comp f).symm
    · exact (IsRightUnital.comp_id g).symm
  rw [h_comp, B.map_comp]

end Monoidal.Product
