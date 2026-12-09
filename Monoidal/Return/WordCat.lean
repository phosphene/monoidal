import Monoidal.Ground.Word
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence

/-!
# Monoidal.Return.WordCat (Thin Free Word Category `WordObj` Lifting `Ground.Word`)

Wraps Tier I `Ground.Word.Word` as `WordObj` forming a thin monoidal category whose
morphisms witness equal word length.
-/

namespace Monoidal.Return

open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Wrapper lifting Tier I `Word` to the thin monoidal category of equal-length words. -/
structure WordObj where
  word : Word
  deriving DecidableEq, Repr

inductive WordHom : WordObj → WordObj → Type 0 where
  | can {v w : WordObj} (h : length v.word = length w.word) : WordHom v w

theorem WordHom.subsingleton (v w : WordObj) (f g : WordHom v w) : f = g := by
  cases f; cases g; rfl

instance : Quiver.{0, 0} WordObj where Hom := WordHom
instance : HasId.{0, 0} WordObj where id _ := .can rfl
instance : HasComp.{0, 0} WordObj where
  comp f g := match f, g with | .can h1, .can h2 => .can (h1.trans h2)
instance : IsAssociative.{0, 0} WordObj where assoc _ _ _ := WordHom.subsingleton _ _ _ _
instance : IsLeftUnital.{0, 0} WordObj where id_comp _ := WordHom.subsingleton _ _ _ _
instance : IsRightUnital.{0, 0} WordObj where comp_id _ := WordHom.subsingleton _ _ _ _
instance : IsUnital.{0, 0} WordObj where
instance : Category.{0, 0} WordObj where

def wordTensor : (WordObj × WordObj) ⥤ WordObj where
  obj p := ⟨.tensor p.1.word p.2.word⟩
  map f := match f.fst, f.snd with
    | .can h1, .can h2 => .can (by show length _ + length _ = length _ + length _; rw [h1, h2])
  map_id _ := WordHom.subsingleton _ _ _ _
  map_comp _ _ := WordHom.subsingleton _ _ _ _

instance : HasTensor.{0, 0} WordObj where tensor := wordTensor; unit := ⟨.unit⟩
instance : HasAssociator.{0, 0} WordObj where
  associator _ _ _ :=
    { hom := .can (by dsimp [tensorObj, HasTensor.tensor, wordTensor, length]; omega),
      inv := .can (by dsimp [tensorObj, HasTensor.tensor, wordTensor, length]; omega),
      hom_inv_id := WordHom.subsingleton _ _ _ _, inv_hom_id := WordHom.subsingleton _ _ _ _ }
  naturality _ _ _ := WordHom.subsingleton _ _ _ _
instance : HasUnitors.{0, 0} WordObj where
  leftUnitor _ :=
    { hom := .can (by dsimp [tensorObj, HasTensor.tensor, HasTensor.unit, wordTensor, length]; exact Nat.zero_add _),
      inv := .can (by dsimp [tensorObj, HasTensor.tensor, HasTensor.unit, wordTensor, length]; exact (Nat.zero_add _).symm),
      hom_inv_id := WordHom.subsingleton _ _ _ _, inv_hom_id := WordHom.subsingleton _ _ _ _ }
  rightUnitor _ :=
    { hom := .can (by dsimp [tensorObj, HasTensor.tensor, HasTensor.unit, wordTensor, length]),
      inv := .can (by dsimp [tensorObj, HasTensor.tensor, HasTensor.unit, wordTensor, length]),
      hom_inv_id := WordHom.subsingleton _ _ _ _, inv_hom_id := WordHom.subsingleton _ _ _ _ }
  left_naturality _ := WordHom.subsingleton _ _ _ _
  right_naturality _ := WordHom.subsingleton _ _ _ _
instance : HasPentagon.{0, 0} WordObj where pentagon _ _ _ _ := WordHom.subsingleton _ _ _ _
instance : HasTriangle.{0, 0} WordObj where triangle _ _ := WordHom.subsingleton _ _ _ _
instance : MonoidalCategory.{0, 0} WordObj where

end Monoidal.Return
