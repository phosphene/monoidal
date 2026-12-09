import Monoidal.Ground.Ordinal
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence

/-!
# Monoidal.Return.SimplexCat (Full Monoidal Category Structure on Δ = `Simplex`)

Lifts Tier I `Ground.Ordinal` into a collision-free wrapper `Simplex` (no global `Quiver Nat`)
equipped with complete `Category Simplex`, `HasTensor`, `HasAssociator`, `HasUnitors`,
`HasPentagon`, `HasTriangle`, and `MonoidalCategory Simplex` (Mac Lane *CWM* VII.5).
-/

namespace Monoidal.Return

open Monoidal.Ground.Ordinal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Wrapper for finite ordinals in the augmented simplicial category `Δ`. -/
structure Simplex where
  dim : Nat
  deriving DecidableEq, Repr

instance : Quiver.{0, 0} Simplex where Hom m n := OrdMap m.dim n.dim
instance : HasId.{0, 0} Simplex where id m := OrdMap.id m.dim
instance : HasComp.{0, 0} Simplex where comp f g := OrdMap.comp f g
instance : IsAssociative.{0, 0} Simplex where assoc f g h := OrdMap.comp_assoc f g h
instance : IsLeftUnital.{0, 0} Simplex where id_comp f := OrdMap.id_comp f
instance : IsRightUnital.{0, 0} Simplex where comp_id f := OrdMap.comp_id f
instance : IsUnital.{0, 0} Simplex where
instance : Category.{0, 0} Simplex where

/-- Ordinal addition bifunctor `+ : Δ × Δ ⥤ Δ`. -/
def simplexAdd : (Simplex × Simplex) ⥤ Simplex where
  obj p := ⟨p.1.dim + p.2.dim⟩
  map f := addMap f.fst f.snd
  map_id p := addMap_id p.1.dim p.2.dim
  map_comp f g := addMap_comp f.fst g.fst f.snd g.snd

instance : HasTensor.{0, 0} Simplex where tensor := simplexAdd; unit := ⟨0⟩

private def castIso {m n : Simplex} (h : m.dim = n.dim) : Iso Simplex m n where
  hom := OrdMap.cast h
  inv := OrdMap.cast h.symm
  hom_inv_id := OrdMap.ext fun _ => rfl
  inv_hom_id := OrdMap.ext fun _ => rfl

instance : HasAssociator.{0, 0} Simplex where
  associator a b c := castIso (Nat.add_assoc a.dim b.dim c.dim).symm
  naturality f g h := addMap_cast_assoc f g h

instance : HasUnitors.{0, 0} Simplex where
  leftUnitor a := castIso (Nat.zero_add a.dim)
  rightUnitor a := castIso (Nat.add_zero a.dim)
  left_naturality f := addMap_cast_zero_left f
  right_naturality f := addMap_cast_zero_right f

instance : HasPentagon.{0, 0} Simplex where
  pentagon a b c d := by
    apply OrdMap.ext; intro k; apply Fin.ext
    simp only [HasComp.comp, OrdMap.comp, tensorObj, tensorHom, HasTensor.tensor,
      simplexAdd, HasAssociator.associator, castIso, HasId.id, OrdMap.id, OrdMap.cast, addMap]
    split <;> dsimp only <;> split <;> (try dsimp only at *) <;> omega

instance : HasTriangle.{0, 0} Simplex where
  triangle a c := by
    apply OrdMap.ext; intro k; apply Fin.ext
    simp only [HasComp.comp, OrdMap.comp, tensorObj, tensorHom, HasTensor.tensor, HasTensor.unit,
      simplexAdd, HasAssociator.associator, HasUnitors.leftUnitor, HasUnitors.rightUnitor,
      castIso, HasId.id, OrdMap.id, OrdMap.cast, addMap]
    split <;> dsimp only <;> split <;> (try dsimp only at *) <;> omega

instance : MonoidalCategory.{0, 0} Simplex where

end Monoidal.Return
