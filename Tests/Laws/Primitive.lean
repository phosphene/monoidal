import Plausible
import Monoidal.Primitive
import Tests.Laws.Core

namespace Phosphene.Testing.Laws

open Plausible Decorations
open Monoidal.Primitive
open Phosphene.Testing

/-- Tests strictly `IsAssociative` delta; does not assume or test identities. -/
def associativeLaws (C : Type u) [Quiver C] [HasComp C]
    [SampleableExt C]
    [∀ X Y : C, SampleableExt (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsAssociative"
  properties := [
    ⟨"associative", fun cfg => checkProp (p := ∀ (W X Y Z : C)
        (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        (((f ≫ g) ≫ h) == (f ≫ (g ≫ h))) = true) cfg⟩
  ]

/-- Tests strictly `IsLeftUnital` delta. -/
def leftUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [SampleableExt C]
    [∀ X Y : C, SampleableExt (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsLeftUnital"
  properties := [
    ⟨"id_comp", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((𝟙 X ≫ f) == f) = true) cfg⟩
  ]

/-- Tests strictly `IsRightUnital` delta. -/
def rightUnitalLaws (C : Type u) [Quiver C] [HasId C] [HasComp C]
    [SampleableExt C]
    [∀ X Y : C, SampleableExt (X ⟶ Y)]
    [∀ X Y : C, BEq (X ⟶ Y)] : Laws where
  typeclass := "IsRightUnital"
  properties := [
    ⟨"comp_id", fun cfg => checkProp (p := ∀ (X Y : C) (f : X ⟶ Y),
        ((f ≫ 𝟙 Y) == f) = true) cfg⟩
  ]

end Phosphene.Testing.Laws
