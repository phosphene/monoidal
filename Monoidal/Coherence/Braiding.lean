import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Basic

universe v u

/-!
# Monoidal.Coherence.Braiding (Braided Monoidal Categories)

## Conceptual Genealogy
Saunders Mac Lane (1971 / 1997 Second Edition), *CWM*, Chapter XI.
André Joyal and Ross Street (1993), *Braided Tensor Categories*, Adv. Math. 102.
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- A Braided Monoidal Category (Joyal-Street 1993, Mac Lane XI.1). -/
class BraidedMonoidalCategory (M : Type u) [Category.{v} M] [HasTensor.{v} M]
    [HasAssociator.{v} M] [HasUnitors.{v} M] [HasPentagon.{v} M] [HasTriangle.{v} M]
    [MonoidalCategory.{v, u} M] where
  braiding (a b : M) : Iso M (a ⊗ b) (b ⊗ a)
  braiding_naturality : ∀ {a a' b b' : M} (f : a ⟶ a') (g : b ⟶ b'),
    (f ⊗_hom g) ≫ (braiding a' b').hom = (braiding a b).hom ≫ (g ⊗_hom f)
  hexagon_one : ∀ (a b c : M),
    (HasAssociator.associator a b c).inv ≫
    (braiding a (b ⊗ c)).hom ≫
    (HasAssociator.associator b c a).inv =
    ((braiding a b).hom ⊗_hom 𝟙 c) ≫
    (HasAssociator.associator b a c).inv ≫
    (𝟙 b ⊗_hom (braiding a c).hom)
  hexagon_two : ∀ (a b c : M),
    (HasAssociator.associator a b c).hom ≫
    (braiding (a ⊗ b) c).hom ≫
    (HasAssociator.associator c a b).hom =
    (𝟙 a ⊗_hom (braiding b c).hom) ≫
    (HasAssociator.associator a c b).hom ≫
    ((braiding a c).hom ⊗_hom 𝟙 b)

end Monoidal.Coherence
