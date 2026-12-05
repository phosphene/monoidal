import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Coherence

/-!
# Monoidal.Test.Tier1_Coherence (Mac Lane Pentagon and Triangle Verification)

## Verification Intent
1. Construct the strict monoidal category on Unit with additive (Int, +) morphisms.
2. Verify HasTensor bifunctor operation and identity/composition preservation.
3. Verify HasAssociator with identity associators (strict monoidal case).
4. Verify HasUnitors with identity unitors.
5. Verify Mac Lane's Pentagon identity (VII.1.5) holds at compile time.
6. Verify Mac Lane's Triangle identity (VII.1.7) holds at compile time.
7. Verify Kelly's unit equality λ_e = ρ_e holds.
-/

namespace Monoidal.Test.Tier1_Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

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

-- Monoidal structure: tensor on objects is () ⊗ () = ()
-- tensor on morphisms is f ⊗_hom g = f + g
def unitTensor : (Unit × Unit) ⥤ Unit where
  obj _ := ()
  map p := ⟨p.fst.val + p.snd.val⟩
  map_id _ := by
    dsimp [HasId.id]
  map_comp p q := by
    dsimp [HasComp.comp]
    congr 1
    omega

instance : HasTensor Unit where
  tensor := unitTensor
  unit := ()

-- Strict associator: α a b c is identity morphism (0)
instance : HasAssociator Unit where
  associator _ _ _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  naturality f g h := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor]
    congr 1
    omega

-- Strict unitors: λ and ρ are identity morphisms (0)
instance : HasUnitors Unit where
  leftUnitor _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  rightUnitor _ := {
    hom := ⟨0⟩
    inv := ⟨0⟩
    hom_inv_id := by dsimp [HasComp.comp, HasId.id]
    inv_hom_id := by dsimp [HasComp.comp, HasId.id]
  }
  left_naturality f := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasId.id]
    congr 1
    omega
  right_naturality f := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasId.id]
    congr 1
    omega

instance : HasPentagon Unit where
  pentagon _ _ _ _ := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasAssociator.associator, HasId.id]

instance : HasTriangle Unit where
  triangle _ _ := by
    dsimp [HasComp.comp, tensorHom, HasTensor.tensor, unitTensor, HasAssociator.associator, HasUnitors.rightUnitor, HasUnitors.leftUnitor, HasId.id]

instance : MonoidalCategory Unit where

-- Guard tests verifying evaluation of Pentagon and Triangle
def testPentagonEvaluation : Bool :=
  let α := (HasAssociator.associator () () ()).hom
  let leftSide : IntHom () () := α ≫ α
  let rightSide : IntHom () () := (𝟙 () ⊗_hom α) ≫ α ≫ (α ⊗_hom 𝟙 ())
  leftSide.val == rightSide.val && leftSide.val == 0

#guard testPentagonEvaluation = true

def testTriangleEvaluation : Bool :=
  let α := (HasAssociator.associator () () ()).hom
  let ρ := (HasUnitors.rightUnitor ()).hom
  let lmb := (HasUnitors.leftUnitor ()).hom
  let leftSide : IntHom () () := α ≫ (ρ ⊗_hom 𝟙 ())
  let rightSide : IntHom () () := (𝟙 () ⊗_hom lmb)
  leftSide.val == rightSide.val && leftSide.val == 0

#guard testTriangleEvaluation = true

def testKellyUnitEquality : Bool :=
  let lmb_e := (HasUnitors.leftUnitor (𝟙_M : Unit)).hom
  let ρ_e := (HasUnitors.rightUnitor (𝟙_M : Unit)).hom
  lmb_e.val == ρ_e.val

#guard testKellyUnitEquality = true

end Monoidal.Test.Tier1_Coherence
