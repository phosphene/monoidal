import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Opposite

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.Limit.Dinatural (Dinatural Transformations)

## Conceptual Genealogy
Saunders Mac Lane (1971), *Categories for the Working Mathematician*, Chapter IX.4 ("Diagonal Naturality", pp. 218–222).

## Definition & Structure
Let `C` and `B` be categories, and let `S, T : Cᵒᵖ × C ⥤ B` be bifunctors.
A dinatural transformation `α : S ⇛ T` is a family of morphisms
`α_c : S(c, c) ⟶ T(c, c)` in `B` such that for every arrow `f : c ⟶ c'` in `C`,
the following hexagonal diagram commutes:

```text
               S(c, c) ─────────── α_c ──────────> T(c, c)
                  │                                   │
               S(fᵒᵖ, 1_c)                         T(1_c, f)
                  v                                   v
               S(c', c)                            T(c, c')
                  │                                   │
               S(1_{c'}, f)                        T(fᵒᵖ, 1_{c'})
                  v                                   v
               S(c', c') ───────── α_{c'} ────────> T(c', c')
```
Here:
- `(fᵒᵖ, 1_c)` is an arrow `(op c', c) ⟶ (op c, c)` in `Cᵒᵖ × C`.
  So `S(fᵒᵖ, 1_c) : S(op c', c) ⟶ S(op c, c)`.
- `(1_{c'}, f)` is an arrow `(op c', c) ⟶ (op c', c')` in `Cᵒᵖ × C`.
  So `S(1_{c'}, f) : S(op c', c) ⟶ S(op c', c')`.

Therefore, the two paths originating at `S(op c', c)` and ending at `T(op c, c')` are:
Path 1: `S(op c', c) ── S(fᵒᵖ, 1_c) ──> S(op c, c) ── α_c ──> T(op c, c) ── T(1_c, f) ──> T(op c, c')`
Path 2: `S(op c', c) ── S(1_{c'}, f) ──> S(op c', c') ── α_{c'} ──> T(op c', c') ── T(fᵒᵖ, 1_{c'}) ──> T(op c, c')`
This is Mac Lane's exact hexagon (1)!
-/

namespace Monoidal.Limit

open Monoidal
open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Product

/-- In `Cᵒᵖ × C`, arrow `(fᵒᵖ, 1_c) : (op c', c) ⟶ (op c, c)`. -/
def dinatSourceLeft {C : Type u₁} [Category.{v₁} C] {c c' : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c', c) (op c, c) :=
  ⟨⟨f⟩, HasId.id c⟩

/-- In `Cᵒᵖ × C`, arrow `(1_{c'}, f) : (op c', c) ⟶ (op c', c')`. -/
def dinatSourceRight {C : Type u₁} [Category.{v₁} C] (c' : C) {c : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c', c) (op c', c') :=
  ⟨⟨HasId.id c'⟩, f⟩

/-- In `Cᵒᵖ × C`, arrow `(1_c, f) : (op c, c) ⟶ (op c, c')`. -/
def dinatTargetRight {C : Type u₁} [Category.{v₁} C] (c : C) {c' : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c, c) (op c, c') :=
  ⟨⟨HasId.id c⟩, f⟩

/-- In `Cᵒᵖ × C`, arrow `(fᵒᵖ, 1_{c'}) : (op c', c') ⟶ (op c, c')`. -/
def dinatTargetLeft {C : Type u₁} [Category.{v₁} C] {c c' : C} (f : c ⟶ c') :
    ProdHom Cᵒᵖ C (op c', c') (op c, c') :=
  ⟨⟨f⟩, HasId.id c'⟩

/-- A dinatural transformation between bifunctors `S, T : Cᵒᵖ × C ⥤ B` (Mac Lane IX.4.1). -/
structure DinaturalTransformation
    {C : Type u₁} [Category.{v₁} C]
    {B : Type u₂} [Category.{v₂} B]
    (S T : (Cᵒᵖ × C) ⥤ B) where
  app (c : C) : S.obj (op c, c) ⟶ T.obj (op c, c)
  dinaturality {c c' : C} (f : c ⟶ c') :
    (S.map (dinatSourceLeft f) ≫ app c) ≫ T.map (dinatTargetRight c f) =
    (S.map (dinatSourceRight c' f) ≫ app c') ≫ T.map (dinatTargetLeft f)

end Monoidal.Limit
