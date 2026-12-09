import Monoidal.Ground.Ordinal
import Monoidal.Primitive
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Return.SimplexCat

universe v u

/-!
# Monoidal.Return.UniversalMonoid (The Genuine Internal Monoid `1 ∈ Δ`)

Constructs the ACTUAL `universalMonoid : MonoidIn Simplex` (carrier `⟨1⟩`, `μ = σ_0`, `η = δ_0`)
inside the verified `MonoidalCategory Simplex` (Mac Lane *CWM* VII.5, p. 175), plus
computable universal object evaluation `evalUniversalObj` into any monoidal category `B`.
-/

namespace Monoidal.Return

open Monoidal.Ground.Ordinal
open Monoidal.Primitive
open Monoidal.Coherence
open Monoidal.InternalMonoid

/-- Any two morphisms into the terminal ordinal `⟨1⟩` in `Simplex` are equal. -/
theorem simplex_to_one_unique {n : Simplex} (f g : n ⟶ ⟨1⟩) : f = g := by
  apply OrdMap.ext; intro k; apply Fin.ext
  have hf : (f.toFun k).val < 1 := (f.toFun k).isLt
  have hg : (g.toFun k).val < 1 := (g.toFun k).isLt
  omega

/-- The canonical universal internal monoid `⟨1, σ_0, δ_0⟩` in `MonoidalCategory Simplex`. -/
def universalMonoid : MonoidIn Simplex where
  carrier := ⟨1⟩
  mul := sigma 1 ⟨0, by decide⟩
  unit := delta 0 ⟨0, by decide⟩
  assoc := simplex_to_one_unique _ _
  left_unit := simplex_to_one_unique _ _
  right_unit := simplex_to_one_unique _ _

private def evalUniversalNat {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) : Nat → B
  | 0 => 𝟙_M
  | 1 => M.carrier
  | n + 2 => evalUniversalNat M (n + 1) ⊗ M.carrier

/-- Universal object evaluation sending `⟨n⟩ ∈ Δ` to the `n`-fold tensor power of `M.carrier`. -/
def evalUniversalObj {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) (s : Simplex) : B :=
  evalUniversalNat M s.dim

theorem evalUniversalObj_unit {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    evalUniversalObj M ⟨0⟩ = 𝟙_M := rfl

theorem evalUniversalObj_one {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] (M : MonoidIn B) :
    evalUniversalObj M ⟨1⟩ = M.carrier := rfl

end Monoidal.Return
