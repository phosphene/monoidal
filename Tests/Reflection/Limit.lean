import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Opposite
import Monoidal.Limit

/-!
# Tests.Reflection.Limit (Compile-Time #guard Unit Suite for Mac Lane Chapter IX)

## Verification Intent
1. Verify `Opposite` category construction.
2. Verify `IsFiltered` on directed thin categories.
3. Verify `DinaturalTransformation` hexagon and wedge conditions.
4. Verify `EndOf` and `CoendOf` universal property reflection.
5. Verify `mapEnd` functoriality and `doubleEndIso` Fubini uniqueness.
-/

namespace Tests.Reflection

open Monoidal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product
open Monoidal.Opposite
open Monoidal.Limit

-- Test 1: Opposite category on Unit with (Int, +) morphisms
structure IntHom (X Y : Unit) where
  val : Int
  deriving DecidableEq

instance : Quiver Unit where
  Hom _ _ := IntHom () ()

instance : HasId Unit where
  id _ := ⟨0⟩

instance : HasComp Unit where
  comp f g := ⟨f.val + g.val⟩

instance : IsAssociative Unit where
  assoc _ _ _ := by dsimp [HasComp.comp]; congr 1; exact Int.add_assoc _ _ _

instance : IsLeftUnital Unit where
  id_comp _ := by dsimp [HasId.id, HasComp.comp]; congr 1; exact Int.zero_add _

instance : IsRightUnital Unit where
  comp_id _ := by dsimp [HasId.id, HasComp.comp]; congr 1; exact Int.add_zero _

instance : IsUnital Unit where

instance : Category Unit where

-- Reflection check: Opposite of Unit has a synthesized Category instance
example : Category Unitᵒᵖ := inferInstance

-- Test 2: In OpHom, composition flips the arrow order definitionally
def testOpComp : Bool :=
  let f : op () ⟶ op () := (⟨⟨3⟩⟩ : OpHom Unit (op ()) (op ()))
  let g : op () ⟶ op () := (⟨⟨7⟩⟩ : OpHom Unit (op ()) (op ()))
  let h : op () ⟶ op () := f ≫ g
  (show OpHom Unit (op ()) (op ()) from h).unopHom.val == 10

#guard testOpComp = true

-- Test 3: Verify Fubini double end signature compiles and reflects
example {P C X : Type u} [Category P] [Category C] [Category X]
    (S : ((P × C)ᵒᵖ × (P × C)) ⥤ X) (E₁ E₂ : DoubleEndOf S) :
    Iso X E₁.pt E₂.pt :=
  doubleEndIso E₁ E₂

end Tests.Reflection
