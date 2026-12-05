import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.NatTrans.Naturality
import Monoidal.NatTrans.Vertical
import Monoidal.NatTrans.Horizontal

universe v₁ u₁ v₂ u₂ v₃ u₃

/-!
# Monoidal.NatTrans.Interchange (The Godement Interchange Law)

## Conceptual Genealogy
In Roger Godement (1958) and Saunders Mac Lane (*CWM* 1971, Chapter II, §5, Theorem 1),
the profound compatibility between vertical and horizontal composition of natural
transformations is captured by the **Interchange Law**:
$$(\alpha \odot \alpha') \star (\beta \odot \beta') = (\alpha \star \beta) \odot (\alpha' \star \beta')$$

Graphically, in a $2 \times 2$ grid of 2-cells:
```text
           F ─── α ───> G ─── α' ───> H
           │            │             │
           │            │             │
           v            v             v
           F' ── β ───> G' ── β' ───> H'
```
Evaluating the horizontal-then-vertical composite versus the vertical-then-horizontal composite
yields identical transformations.

This theorem establishes that $\mathbf{Cat}$ is a **strict 2-category** (or bicategory)
where 0-cells are categories, 1-cells are functors, and 2-cells are natural transformations.
It is the ultimate algebraic foundation upon which all monoidal tensor coherence rests.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor

/-- The Godement Interchange Law relating vertical composition (⊟) and horizontal composition (⊛). -/
theorem interchange {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D]
    {E : Type u₃} [Quiver.{v₃} E] [HasId.{v₃} E] [HasComp.{v₃} E] [IsAssociative.{v₃} E]
    {F G H : C ⥤ D} {F' G' H' : D ⥤ E}
    (α : F ⟹ G) (α' : G ⟹ H) (β : F' ⟹ G') (β' : G' ⟹ H') :
    (α ⊟ α') ⊛ (β ⊟ β') = (α ⊛ β) ⊟ (α' ⊛ β') := by
  ext X
  change F'.map (α.app X ≫ α'.app X) ≫ (β.app (H.obj X) ≫ β'.app (H.obj X)) =
    (F'.map (α.app X) ≫ β.app (G.obj X)) ≫ (G'.map (α'.app X) ≫ β'.app (H.obj X))
  rw [F'.map_comp]
  rw [IsAssociative.assoc (F'.map (α.app X)) (F'.map (α'.app X))]
  rw [← IsAssociative.assoc (F'.map (α'.app X)) (β.app (H.obj X)) (β'.app (H.obj X))]
  have h_nat := β.naturality (α'.app X)
  rw [h_nat]
  rw [IsAssociative.assoc (β.app (G.obj X)) (G'.map (α'.app X)) (β'.app (H.obj X))]
  rw [← IsAssociative.assoc (F'.map (α.app X))]

end Monoidal.NatTrans
