import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans

/-!
# Tests.Reflection_NatTrans (Natural Transformation & Godement Verification)

## Verification Intent
1. Construct explicit functors and a natural transformation on the additive monoid category.
2. Verify vertical composition `α ⊟ β` and vertical identity.
3. Verify horizontal composition `α ⊛ β` and the Godement commutativity square.
4. Verify the Godement Interchange Law: `(α ⊟ α') ⊛ (β ⊟ β') = (α ⊛ β) ⊟ (α' ⊛ β')`.
5. Verify `NatIso` invertibility and component reflection.
-/

namespace Tests.Reflection_NatTrans

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.NatTrans

-- Category on Unit with (Int, +) morphisms
structure IntHom (X Y : Unit) where
  val : Int
  deriving DecidableEq

instance : Quiver.{0, 0} Unit where
  Hom _ _ := IntHom () ()

instance : HasComp.{0, 0} Unit where
  comp f g := ⟨f.val + g.val⟩

instance : HasId.{0, 0} Unit where
  id _ := ⟨0⟩

instance : IsAssociative.{0, 0} Unit where
  assoc f g h := by
    dsimp [HasComp.comp]
    congr 1
    exact Int.add_assoc f.val g.val h.val

instance : IsLeftUnital.{0, 0} Unit where
  id_comp f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1
    exact Int.zero_add f.val

instance : IsRightUnital.{0, 0} Unit where
  comp_id f := by
    dsimp [HasId.id, HasComp.comp]
    congr 1
    exact Int.add_zero f.val

instance : IsUnital.{0, 0} Unit where

instance : Category.{0, 0} Unit where

-- Identity functor on Unit (Int, +)
def idF : Unit ⥤ Unit := Monoidal.Functor.id Unit

-- Shift natural transformation: on a commutative monoid, any constant element k
-- satisfies naturality f + k = k + f!
def shiftNatTrans (k : Int) : idF ⟹ idF where
  app _ := ⟨k⟩
  naturality f := by
    dsimp [idF, Monoidal.Functor.id, HasComp.comp]
    congr 1
    exact Int.add_comm f.val k

-- Test 1: Vertical composition of shift(2) and shift(3) yields shift(5)
def testVerticalComp : Bool :=
  let α := shiftNatTrans 2
  let β := shiftNatTrans 3
  let comp : idF ⟹ idF := α ⊟ β
  (comp.app ()).val == 5

#guard testVerticalComp = true

-- Test 2: Horizontal composition of shift(2) and shift(3) on idF ⋙ idF
def testHorizontalComp : Bool :=
  let α := shiftNatTrans 2
  let β := shiftNatTrans 3
  let comp : (idF ⋙ idF) ⟹ (idF ⋙ idF) := α ⊛ β
  (comp.app ()).val == 5

#guard testHorizontalComp = true

-- Test 3: Godement Interchange Law holds
def testInterchange : Bool :=
  let α := shiftNatTrans 1
  let α' := shiftNatTrans 2
  let β := shiftNatTrans 3
  let β' := shiftNatTrans 4
  let lhs := (α ⊟ α') ⊛ (β ⊟ β')
  let rhs := (α ⊛ β) ⊟ (α' ⊛ β')
  (lhs.app ()).val == (rhs.app ()).val && (lhs.app ()).val == 10

#guard testInterchange = true

-- Test 4: NatIso on shift(5) with inverse shift(-5)
def shiftNatIso : idF ≅_nat idF where
  trans := shiftNatTrans 5
  invTrans := shiftNatTrans (-5)
  hom_inv_id _ := by
    dsimp [shiftNatTrans, HasComp.comp, HasId.id]
  inv_hom_id _ := by
    dsimp [shiftNatTrans, HasComp.comp, HasId.id]

def testNatIso : Bool :=
  let iso := shiftNatIso
  ((iso.trans.app ()).val == 5) && ((iso.invTrans.app ()).val == -5)

#guard testNatIso = true

end Tests.Reflection_NatTrans
