import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Coherence
import Monoidal.Model.TypeCart.Core

universe u

/-!
# Monoidal.Model.TypeCart.Monoidal (Non-Strict Monoidal & Symmetric Structure on `TypeObj`)

Provides genuinely **non-identity** computable associator `α`, unitors `λ`, `ρ`, and
symmetry `γ` on `TypeObj` (`Prod`, `PUnit`), exercising Kelly, Mac Lane `evalPath`,
`MonoidIn`, and `LeftAction` on a real non-strict model.
-/

namespace Monoidal.Model.TypeCart

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

instance : HasAssociator.{u, u + 1} TypeObj.{u} where
  associator _ _ _ := {
    hom := fun ⟨x, ⟨y, z⟩⟩ => ⟨⟨x, y⟩, z⟩
    inv := fun ⟨⟨x, y⟩, z⟩ => ⟨x, ⟨y, z⟩⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  naturality _ _ _ := rfl

instance : HasUnitors.{u, u + 1} TypeObj.{u} where
  leftUnitor _ := {
    hom := fun ⟨.unit, x⟩ => x
    inv := fun x => ⟨.unit, x⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  rightUnitor _ := {
    hom := fun ⟨x, .unit⟩ => x
    inv := fun x => ⟨x, .unit⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  left_naturality _ := rfl
  right_naturality _ := rfl

instance : HasPentagon.{u, u + 1} TypeObj.{u} where
  pentagon _ _ _ _ := rfl

instance : HasTriangle.{u, u + 1} TypeObj.{u} where
  triangle _ _ := rfl

instance : MonoidalCategory.{u, u + 1} TypeObj.{u} where

instance : BraidedMonoidalCategory.{u, u + 1} TypeObj.{u} where
  braiding _ _ := {
    hom := fun ⟨x, y⟩ => ⟨y, x⟩
    inv := fun ⟨y, x⟩ => ⟨x, y⟩
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  braiding_naturality _ _ := rfl
  hexagon_one _ _ _ := rfl
  hexagon_two _ _ _ := rfl

instance : SymmetricMonoidalCategory.{u, u + 1} TypeObj.{u} where
  symmetry _ _ := rfl

end Monoidal.Model.TypeCart
