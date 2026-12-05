import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product

/-!
# Monoidal.Test.Tier1_Product (Product Category & Bifunctor Verification)

## Verification Intent
1. Form product category Unit × Unit over additive group (Int, +).
2. Verify componentwise composition of ProdHom: `(f1, g1) ≫ (f2, g2) = (f1 ≫ f2, g1 ≫ g2)`.
3. Construct explicit Bifunctor (addition of Ints) `(Unit × Unit) ⥤ Unit`.
4. Verify Mac Lane's Bifunctor Factorization Theorem:
   `B.map (f, g) = B.map (f, 𝟙) ≫ B.map (𝟙, g)`.
5. Verify partial evaluation functors `fixFirst` and `fixSecond`.
-/

namespace Monoidal.Test.Tier1_Product

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.NatTrans
open Monoidal.Product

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

-- Test 1: Product category composition on Unit × Unit
def testProdComp : Bool :=
  let p1 : ((), ()) ⟶ ((), ()) := ⟨⟨2⟩, ⟨3⟩⟩
  let p2 : ((), ()) ⟶ ((), ()) := ⟨⟨4⟩, ⟨5⟩⟩
  let p12 : ((), ()) ⟶ ((), ()) := p1 ≫ p2
  (p12.fst.val == 6) && (p12.snd.val == 8)

#guard testProdComp = true

-- Test 2: Bifunctor (Unit × Unit) ⥤ Unit representing binary addition: (m, n) ↦ m + n
def addBifunctor : Bifunctor Unit Unit Unit where
  obj _ := ()
  map p := ⟨p.fst.val + p.snd.val⟩
  map_id _ := by
    dsimp [HasId.id]
  map_comp p q := by
    dsimp [HasComp.comp]
    congr 1
    omega

-- Test 3: Verification of Mac Lane's factorization on addBifunctor
def testFactorization : Bool :=
  let f : IntHom () () := ⟨3⟩
  let g : IntHom () () := ⟨7⟩
  let direct := addBifunctor.map (show ((), ()) ⟶ ((), ()) from ⟨f, g⟩)
  let left := addBifunctor.map (show ((), ()) ⟶ ((), ()) from ⟨f, 𝟙 ()⟩)
  let right := addBifunctor.map (show ((), ()) ⟶ ((), ()) from ⟨𝟙 (), g⟩)
  let factored : IntHom () () := left ≫ right
  direct.val == factored.val && direct.val == 10

#guard testFactorization = true

-- Test 4: Partial evaluation functors fixFirst and fixSecond
def testFixing : Bool :=
  let B_fixed2 := fixSecond addBifunctor ()
  let B_fixed1 := fixFirst addBifunctor ()
  let m1 := B_fixed2.map (show () ⟶ () from ⟨5⟩)
  let m2 := B_fixed1.map (show () ⟶ () from ⟨8⟩)
  (m1.val == 5) && (m2.val == 8)

#guard testFixing = true

end Monoidal.Test.Tier1_Product
