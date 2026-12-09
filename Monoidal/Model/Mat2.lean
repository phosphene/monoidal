import Monoidal.Ground.Algebra.Mat2
import Monoidal.Primitive
import Monoidal.Opposite

/-!
# Monoidal.Model.Mat2 (Non-Commutative Single-Object 2×2 Matrix Category)

Lifts `Ground.Algebra.Mat2` to a single-object category `Mat2Obj`, proving that `Op`
genuinely reverses morphism composition (`f ≫_op g ≠ f ≫ g`).
-/

namespace Monoidal.Model.Mat2

open Monoidal
open Monoidal.Ground.Algebra
open Monoidal.Primitive

/-- Single object of the 2×2 matrix monoid category over `ℤ/5ℤ`. -/
inductive Mat2Obj where
  | pt
  deriving DecidableEq, Repr

instance : Quiver.{0, 0} Mat2Obj where Hom _ _ := Mat2
instance : HasId.{0, 0} Mat2Obj where id _ := Mat2.id
instance : HasComp.{0, 0} Mat2Obj where comp := Mat2.mul
instance : IsAssociative.{0, 0} Mat2Obj where assoc := Mat2.mul_assoc
instance : IsLeftUnital.{0, 0} Mat2Obj where id_comp := Mat2.id_mul
instance : IsRightUnital.{0, 0} Mat2Obj where comp_id := Mat2.mul_id
instance : IsUnital.{0, 0} Mat2Obj where
instance : Category.{0, 0} Mat2Obj where

/-- Proves `Opposite` genuinely reverses composition on non-commutative `Mat2Obj`. -/
theorem op_reverses_comp :
    ((opHom (C := Mat2Obj) (X := .pt) (Y := .pt) Mat2.e00 ≫
      opHom (C := Mat2Obj) (X := .pt) (Y := .pt) Mat2.e01).unopHom) ≠
    HasComp.comp (Obj := Mat2Obj) (X := .pt) (Y := .pt) (Z := .pt) Mat2.e00 Mat2.e01 := by
  intro h; exact Mat2.not_comm h.symm

end Monoidal.Model.Mat2
