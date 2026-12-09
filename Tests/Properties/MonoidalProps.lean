import Monoidal
import Tests.Laws.Core
import Tests.Laws.Primitive
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.MonoidalProps (Layer 3a Plausible Atomic Laws & Property Suites)

Executes:
1. Flat, non-inheriting atomic `Laws` bundles (`associativeLaws`, `leftUnitalLaws`,
   `rightUnitalLaws`) on the non-commutative `Mat2Obj` category.
2. Randomized `Plausible` property checks across `ZMod5`, `Mat2`, `Word`, `BraidedObj`,
   and `OrdMap3`.
-/

namespace Tests.Properties

open Monoidal.Ground.Algebra
open Monoidal.Ground.Word
open Monoidal.Ground.Ordinal
open Monoidal.Primitive
open Monoidal.Coherence
open Monoidal.Model.BraidedZMod
open Monoidal.Model.Mat2
open Phosphene.Testing
open Phosphene.Testing.Laws

def runPlausiblePropertySuites (cfg : Plausible.Configuration) : IO Unit := do
  -- 1. Atomic Laws bundles on non-commutative Mat2Obj
  let passAssoc ← lawsCheck (associativeLaws Mat2Obj) cfg
  let passLeft  ← lawsCheck (leftUnitalLaws Mat2Obj) cfg
  let passRight ← lawsCheck (rightUnitalLaws Mat2Obj) cfg
  if !(passAssoc && passLeft && passRight) then
    throw <| IO.userError "[LAWS FAIL] Atomic Laws suite failed on Mat2Obj."

  -- 2. Ground ZMod5 & Mat2 randomized properties
  assertPlausible "ZMod5.mul_assoc" (∀ (a b c : ZMod5), (a * b) * c = a * (b * c))
  assertPlausible "ZMod5.mul_add" (∀ (a b c : ZMod5), a * (b + c) = a * b + a * c)
  assertPlausible "ZMod5.pow2_add" (∀ (m n : Nat), ZMod5.pow2 ((m % 10) + (n % 10)) = ZMod5.pow2 (m % 10) * ZMod5.pow2 (n % 10))
  assertPlausible "Mat2.mul_assoc" (∀ (x y z : Mat2), Mat2.mul (Mat2.mul x y) z = Mat2.mul x (Mat2.mul y z))

  -- 3. Word normalization invariants
  assertPlausible "Word.leftNormalForm_length" (∀ (w : Word), length (leftNormalForm (length w)) = length w)
  assertPlausible "Word.leftNormalForm_rank_zero" (∀ (w : Word), rank (leftNormalForm (length w)) = 0)

  -- 4. BraidedZMod Yang-Baxter equation on arbitrary degrees
  assertPlausible "BraidedZMod.yang_baxter" (∀ (a b c : BraidedObj),
    (((BraidedMonoidalCategory.braiding a b).hom ⊗_hom 𝟙 c) ≫
     (HasAssociator.associator b a c).inv ≫
     (𝟙 b ⊗_hom (BraidedMonoidalCategory.braiding a c).hom) ≫
     (HasAssociator.associator b c a).hom ≫
     ((BraidedMonoidalCategory.braiding b c).hom ⊗_hom 𝟙 a)).coeff =
    ((HasAssociator.associator a b c).inv ≫
     (𝟙 a ⊗_hom (BraidedMonoidalCategory.braiding b c).hom) ≫
     (HasAssociator.associator a c b).hom ≫
     ((BraidedMonoidalCategory.braiding a c).hom ⊗_hom 𝟙 b) ≫
     (HasAssociator.associator c a b).inv ≫
     (𝟙 c ⊗_hom (BraidedMonoidalCategory.braiding a b).hom) ≫
     (HasAssociator.associator c b a).hom).coeff)

  -- 5. OrdMap3 composition associativity & units
  assertPlausible "OrdMap3.comp_assoc" (∀ (f g h : OrdMap3),
    (f.map.comp g.map).comp h.map = f.map.comp (g.map.comp h.map))
  assertPlausible "OrdMap3.id_laws" (∀ (f : OrdMap3),
    (OrdMap.id 3).comp f.map = f.map ∧ f.map.comp (OrdMap.id 3) = f.map)

end Tests.Properties
