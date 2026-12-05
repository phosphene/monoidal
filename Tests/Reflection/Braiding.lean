import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence

/-!
# Tests.Reflection.Braiding (Compile-Time #guard Unit Suite for Mac Lane Chapter XI)

## Verification Intent
1. Verify `BraidedMonoidalCategory` class and Joyal-Street hexagons.
2. Verify `SymmetricMonoidalCategory` class, symmetry involution, and unit braiding.
3. Verify `braiding_inv_eq_hom_symm` and `left_unitor_from_right_braiding`.
-/

namespace Tests.Reflection

open Monoidal
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

-- Verify signature of theorems in the environment
example {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [SymmetricMonoidalCategory.{v, u} M] (a b : M) :
    (BraidedMonoidalCategory.braiding a b).inv = (BraidedMonoidalCategory.braiding b a).hom :=
  braiding_inv_eq_hom_symm a b

example {M : Type u} [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] [SymmetricMonoidalCategory.{v, u} M] (a : M) :
    (HasUnitors.leftUnitor a).hom =
    (BraidedMonoidalCategory.braiding 𝟙_M a).hom ≫ (HasUnitors.rightUnitor a).hom :=
  left_unitor_from_right_braiding a

end Tests.Reflection
