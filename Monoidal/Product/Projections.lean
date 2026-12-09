import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product.Basic

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Product.Projections (Canonical Projection Functors)

## Conceptual Genealogy
Saunders Mac Lane (1971, *CWM*, Chapter II, §3).
Left and right projection functors $\pi_1 : C \times D \⥤ C$ and $\pi_2 : C \times D \⥤ D$.
-/

namespace Monoidal.Product

open Monoidal.Primitive
open Monoidal.Functor

/-- Canonical left projection functor π₁ : C × D ⥤ C. -/
def fstFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    (C × D) ⥤ C where
  obj X := X.1
  map f := f.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical right projection functor π₂ : C × D ⥤ D. -/
def sndFunctor (C : Type u₁) [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    (D : Type u₂) [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] :
    (C × D) ⥤ D where
  obj X := X.2
  map f := f.snd
  map_id _ := rfl
  map_comp _ _ := rfl

end Monoidal.Product
