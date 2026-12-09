import Monoidal

/-!
# Tests.Diamonds (Real Definitional Equality Diamonds Under Strict Heartbeats)

Verifies that typeclass composition across decomposed mixins synthesizes instances that
agree definitionally (`rfl`) rather than merely propositionally, preventing downstream
rewriting stalls or state explosion.
-/

namespace Tests.Diamonds

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence
open Monoidal.Return
open Monoidal.Model.TypeCart
open Monoidal.Model.BraidedZMod

set_option maxHeartbeats 20000

-- Diamond 1: `Category.toHasComp` vs `Semicategory.toHasComp`
example (C : Type u) [Quiver.{v} C] [HasId.{v} C] [HasComp.{v} C]
    [IsAssociative.{v} C] [IsLeftUnital.{v} C] [IsRightUnital.{v} C] [IsUnital.{v} C]
    [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    @HasComp.comp C _ (inferInstance : HasComp C) X Y Z f g = (f ≫ g) := rfl

-- Diamond 2: `(Cᵒᵖ)ᵒᵖ` involutive object & hom round-trip
example (C : Type u) [Quiver.{v} C] (X Y : C) (f : X ⟶ Y) :
    (op (op X)).unop.unop = X ∧ (opHom (opHom f)).unopHom.unopHom = f :=
  ⟨rfl, rfl⟩

-- Diamond 3: `SymmetricMonoidalCategory` → `BraidedMonoidalCategory` → `MonoidalCategory` tensor diamond
example (B : Type u) [Category.{v} B] [HasTensor.{v} B] [HasAssociator.{v} B]
    [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    [MonoidalCategory.{v} B] [BraidedMonoidalCategory.{v} B] [SymmetricMonoidalCategory.{v} B]
    (a b : B) :
    (HasTensor.tensor (B := B)).obj (a, b) = (a ⊗ b) := rfl

-- Diamond 4: Concrete `TypeObj` symmetric monoidal product vs raw `Prod`
example (A B : TypeObj.{0}) : (A ⊗ B).carrier = (A.carrier × B.carrier) := rfl

-- Diamond 5: Concrete `BraidedObj` tensor object vs degree addition
example (a b : BraidedObj) : (a ⊗ b).deg = a.deg + b.deg := rfl

-- Diamond 6: Concrete `Simplex` tensor object vs ordinal dimension addition
example (m n : Simplex) : (m ⊗ n).dim = m.dim + n.dim := rfl

-- Diamond 7: Product functor componentwise object & morphism projection
example (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (X Y : C × D) (f : X ⟶ Y) :
    (fstFunctor C D).obj X = X.1 ∧ (sndFunctor C D).obj X = X.2 ∧
    (fstFunctor C D).map f = f.fst ∧ (sndFunctor C D).map f = f.snd :=
  ⟨rfl, rfl, rfl, rfl⟩

end Tests.Diamonds
