import Monoidal

/-!
# Tests.API.MonoidalAPI (Compile-Time Public API Surface Verification)

Verifies that all public theorems and constructions across Tiers I–VI remain accessible,
well-typed, and free of unintended signature drift, without emitting build chatter.
-/

namespace Tests.API

open Monoidal
open Monoidal.Ground.Order
open Monoidal.Ground.Word
open Monoidal.Ground.Ordinal
open Monoidal.Ground.Algebra
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.Coherence.BinaryWords
open Monoidal.InternalMonoid
open Monoidal.Action
open Monoidal.Limit
open Monoidal.Return
open Monoidal.Model.TypeCart
open Monoidal.Model.BraidedZMod
open Monoidal.Model.Mat2

-- Tier I: Autonomous Ground
example := @Preorder.le_trans
example := @OrderedMonoid.mul_le_mul
example := @leftNormalForm_rank_zero
example := @OrdMap.comp_assoc
example := @delta_comp_delta
example := @sigma_comp_sigma
example := @delta_sigma_lt
example := @delta_sigma_same
example := @delta_sigma_succ
example := @delta_sigma_gt
example := @ZMod5.pow2_add
example := @Mat2.not_comm

-- Tier II: Categorical Core + Morphism Cancellation + Godement Interchange
example := @Iso.cancel_left
example := @Iso.cancel_right
example := @interchange

-- Tier III: Coherence (Kelly, Braiding, Symmetric, Syntactic Mac Lane Coherence)
example := @kelly_right_unitor_tensor
example := @kelly_left_unitor_tensor
example := @kelly_unit_coherence
example := @braiding_right_unitor
example := @braiding_left_unitor
example := @yang_baxter
example := @braiding_inv_eq_hom_symm
example := @left_unitor_from_right_braiding
example := @mac_lane_coherence
example := @coherenceIso
example := @toLeftNormal

-- Tier IV: Higher Categorical Constructions (Internal Monoids, Actions, Categorical Fubini)
example := @MonoidIn
example := @Monoidal.InternalMonoid.forget
example := @LeftAction
example := @leftRegular
example := @rightRegular
example := @iteratedEndIsoDoubleEnd
example := @doubleEndSwapIso

-- Tier V: Return Layer (Thin, PreorderCat, Simplex, UniversalMonoid, MonoidCat, WordCat, NatTransEnd)
example := @Thin
example := @PreorderCat
example := @Simplex
example := @universalMonoid
example := @evalUniversalObj
example := @MonoidCat
example := @monoidIn_return_roundtrip
example := @WordObj
example := @natTrans_wedge_roundtrip
example := @wedge_natTrans_roundtrip

-- Tier VI: Concrete Separating Models (TypeCart, BraidedZMod, Mat2)
example := @TypeObj
example := @BraidedObj
example := @braiding_not_symmetric
example := @Mat2Obj
example := @op_reverses_comp

-- Scoped notation sanity check (only active when explicitly opened)
section ScopedCheck
open scoped Monoidal.Primitive Monoidal.Morphism Monoidal.Functor Monoidal.NatTrans
open scoped Monoidal.Coherence Monoidal.Opposite

example {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : 𝟙 X ≫ f = f :=
  IsLeftUnital.id_comp f

example {B : Type u} [Category.{v} B] [HasTensor.{v} B] (a b : B) : B :=
  a ⊗ b

example (C : Type u) : Type u := Cᵒᵖ
end ScopedCheck

end Tests.API
