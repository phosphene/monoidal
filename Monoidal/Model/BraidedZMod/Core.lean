import Monoidal.Ground.Algebra.ZMod5
import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor

/-!
# Monoidal.Model.BraidedZMod.Core (Objects, Morphisms & Tensor for `BraidedObj`)

Micro-module defining the graded category `BraidedObj` with `ZMod5` scalar morphisms
and additive tensor bifunctor.
-/

namespace Monoidal.Model.BraidedZMod

open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Objects of the `ℤ/5ℤ`-phase braided monoidal category. -/
structure BraidedObj where
  deg : Nat
  deriving DecidableEq, Repr

/-- Morphisms exist between equal degrees and carry a scalar in `ZMod5`. -/
structure BraidedHom (X Y : BraidedObj) where
  eq : X = Y
  coeff : ZMod5
  deriving DecidableEq, Repr

theorem BraidedHom.ext {X Y : BraidedObj} {f g : BraidedHom X Y} (h : f.coeff = g.coeff) : f = g := by
  cases f; cases g; congr

instance : Quiver.{0, 0} BraidedObj where Hom := BraidedHom
instance : HasId.{0, 0} BraidedObj where id _ := ⟨rfl, 1⟩
instance : HasComp.{0, 0} BraidedObj where
  comp f g := ⟨f.eq.trans g.eq, f.coeff * g.coeff⟩
instance : IsAssociative.{0, 0} BraidedObj where
  assoc f g h := BraidedHom.ext (ZMod5.mul_assoc f.coeff g.coeff h.coeff)
instance : IsLeftUnital.{0, 0} BraidedObj where
  id_comp f := BraidedHom.ext (ZMod5.one_mul f.coeff)
instance : IsRightUnital.{0, 0} BraidedObj where
  comp_id f := BraidedHom.ext (ZMod5.mul_one f.coeff)
instance : IsUnital.{0, 0} BraidedObj where
instance : Category.{0, 0} BraidedObj where

def braidedTensor : (BraidedObj × BraidedObj) ⥤ BraidedObj where
  obj p := ⟨p.1.deg + p.2.deg⟩
  map f := ⟨by rw [f.fst.eq, f.snd.eq], f.fst.coeff * f.snd.coeff⟩
  map_id _ := BraidedHom.ext (ZMod5.one_mul 1)
  map_comp f g := BraidedHom.ext (by
    change (f.fst.coeff * g.fst.coeff) * (f.snd.coeff * g.snd.coeff) =
      (f.fst.coeff * f.snd.coeff) * (g.fst.coeff * g.snd.coeff)
    rw [ZMod5.mul_assoc, ← ZMod5.mul_assoc g.fst.coeff f.snd.coeff,
        ZMod5.mul_comm g.fst.coeff f.snd.coeff, ZMod5.mul_assoc f.snd.coeff, ← ZMod5.mul_assoc])

instance : HasTensor.{0, 0} BraidedObj where tensor := braidedTensor; unit := ⟨0⟩

def mkBraidedIso {X Y : BraidedObj} (h : X = Y) (c cInv : ZMod5)
    (hl : c * cInv = 1) (hr : cInv * c = 1) : Iso BraidedObj X Y where
  hom := ⟨h, c⟩
  inv := ⟨h.symm, cInv⟩
  hom_inv_id := BraidedHom.ext hl
  inv_hom_id := BraidedHom.ext hr

end Monoidal.Model.BraidedZMod
