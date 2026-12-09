import Monoidal.Ground
import Monoidal.Model.BraidedZMod.Braided
import Tests.Properties.Harness
import Tests.Properties.Generators

/-!
# Tests.Properties.Falsification (Layer 3b Active Plausible Counterexample Falsification)

Actively verifies that `Plausible` refutes 5 false strengthenings with concrete counterexamples
(proving the randomized generator + property harness is sharp and non-vacuous):
1. `SubMagma` subtraction associativity
2. `Mat2` commutativity / `Op` equality
3. `BraidedZMod` symmetry (`γ ≫ γ = 𝟙`)
4. Arbitrary `Fin 3` triple monotonicity
5. Naive `Word.rank` additivity (`rank (v ⊗ w) = rank v + rank w`)
-/

namespace Tests.Properties

open Monoidal.Ground.Algebra
open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Coherence
open Monoidal.Model.BraidedZMod

def runFalsificationSuites : IO Unit := do
  -- 1. False claim: subtraction is associative
  assertFalsified "SubMagma associativity is false"
    (∀ (a b c : Int), (a - b) - c = a - (b - c))

  -- 2. False claim: Mat2 multiplication is commutative (Op = id)
  assertFalsified "Mat2 commutativity is false"
    (∀ (x y : Mat2), Mat2.mul x y = Mat2.mul y x)

  -- 3. False claim: BraidedZMod is symmetric (γ ≫ γ = 𝟙)
  assertFalsified "BraidedZMod symmetry is false"
    (∀ (a b : BraidedObj),
      ((BraidedMonoidalCategory.braiding a b).hom ≫
       (BraidedMonoidalCategory.braiding b a).hom).coeff = ZMod5.one)

  -- 4. False claim: every triple (a, b, c) in Fin 3 is monotone
  assertFalsified "Arbitrary Fin 3 map monotonicity is false"
    (∀ (a b c : Nat), (a % 3) ≤ (b % 3) ∧ (b % 3) ≤ (c % 3))

  -- 5. False claim: Word.rank is additive under tensor
  assertFalsified "Word.rank naive additivity is false"
    (∀ (v w : Word), rank (.tensor v w) = rank v + rank w)

end Tests.Properties
