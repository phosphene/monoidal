import Monoidal.Primitive

namespace Tests.Independence

open Monoidal.Primitive

/-!
# Tier 1: Formal Separating Counter-Models (Mixin Orthogonality)

We prove explicit kernel theorems demonstrating that decomposed algebraic
mixins are mutually independent and non-vacuous.
-/

-- Model 1: HasComp without IsAssociative (Magma with integer subtraction)
-- (x - y) - z ≠ x - (y - z) in general
structure SubHom (X Y : Unit) where
  val : Int
  deriving DecidableEq

instance : Quiver Unit where
  Hom _ _ := SubHom () ()

instance : HasComp Unit where
  comp f g := ⟨f.val - g.val⟩

theorem sub_not_associative : ¬ (∀ (X Y Z W : Unit) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W),
    (f ≫ g) ≫ h = f ≫ (g ≫ h)) := by
  intro hAssoc
  have contra := hAssoc () () () () ⟨10⟩ ⟨5⟩ ⟨2⟩
  dsimp [HasComp.comp] at contra
  injection contra with hEq
  omega

-- Model 2: HasComp + HasId where IsLeftUnital holds but ¬ IsRightUnital
-- Right-projection composition: f ≫ g = g, with 𝟙 () = ⟨0⟩
structure ProjHom (X Y : Unit) where
  val : Nat
  deriving DecidableEq

instance : Quiver Unit where
  Hom _ _ := ProjHom () ()

instance : HasId Unit where
  id _ := ⟨0⟩

instance : HasComp Unit where
  comp _ g := g

instance : IsLeftUnital Unit where
  id_comp _ := rfl

theorem proj_not_right_unital : ¬ (∀ (X Y : Unit) (f : X ⟶ Y),
    f ≫ 𝟙 Y = f) := by
  intro hUnital
  have contra := hUnital () () ⟨1⟩
  dsimp [HasComp.comp, HasId.id] at contra
  injection contra with hEq
  omega

-- Model 3: HasComp + HasId where IsRightUnital holds but ¬ IsLeftUnital
-- Left-projection composition: f ≫ g = f, with 𝟙 () = ⟨0⟩
structure LeftProjHom (X Y : Unit) where
  val : Nat
  deriving DecidableEq

instance : Quiver Unit where
  Hom _ _ := LeftProjHom () ()

instance : HasId Unit where
  id _ := ⟨0⟩

instance : HasComp Unit where
  comp f _ := f

instance : IsRightUnital Unit where
  comp_id _ := rfl

theorem left_proj_not_left_unital : ¬ (∀ (X Y : Unit) (f : X ⟶ Y),
    𝟙 X ≫ f = f) := by
  intro hUnital
  have contra := hUnital () () ⟨1⟩
  dsimp [HasComp.comp, HasId.id] at contra
  injection contra with hEq
  omega

end Tests.Independence
