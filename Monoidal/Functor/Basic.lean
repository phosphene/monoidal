import Monoidal.Primitive
import Monoidal.Functor.ArrowMap
import Monoidal.Functor.PreservesComp
import Monoidal.Functor.PreservesId

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.Functor.Basic (Full Functor Synthesis and Identity/Composition)

## Mathematical Specification
A full functor `F : C ⥤ D` between categories comprises:
- An object map `obj : C → D`.
- An arrow map `map : (X ⟶ Y) → (obj X ⟶ obj Y)`.
- Identity preservation: `map (𝟙 X) = 𝟙 (obj X)`.
- Composition preservation: `map (f ≫ g) = map f ≫ map g`.

We also construct:
- The identity functor `Functor.id C : C ⥤ C`.
- Functor composition `F ⋙ G : C ⥤ E`.
- Associativity and unitality of functor composition.
-/

namespace Monoidal.Functor

open Monoidal.Primitive

/-- A functor between two structures equipped with Quiver, HasId, and HasComp. -/
structure Functor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] extends Prefunctor C D where
  map_id : ∀ (X : C), map (𝟙 X) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    map (f ≫ g) = map f ≫ map g

scoped infixr:26 " ⥤ " => Functor

instance {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (F : C ⥤ D) : PreservesId F.toPrefunctor where
  map_id := F.map_id

instance {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (F : C ⥤ D) : PreservesComp F.toPrefunctor where
  map_comp := F.map_comp

/-- Identity functor on any category / unital magmoidal structure. -/
def id (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C] : C ⥤ C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors F : C ⥤ D and G : D ⥤ E. -/
def comp {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E]
    (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

scoped infixr:80 " ⋙ " => comp

end Monoidal.Functor
