import Monoidal.Primitive
import Monoidal.Functor
import Monoidal.Morphism.Iso
import Monoidal.NatTrans.Naturality
import Monoidal.NatTrans.Vertical

universe v₁ u₁ v₂ u₂

/-!
# Monoidal.NatTrans.Iso (Natural Isomorphisms)

## Conceptual Genealogy
In Eilenberg & Mac Lane (1945, §15) and Mac Lane (1971, Chapter I, §4), two functors
$F, G : C \to D$ are defined as **naturally isomorphic** (or naturally equivalent)
if there exists a natural transformation $\tau : F \implies G$ such that for every $X \in C$,
the component $\tau_X : F(X) \to G(X)$ is an isomorphism in $D$.

Eilenberg and Mac Lane proved the foundational theorem that if each component is invertible,
the family of inverse components $\tau_X^{-1}$ automatically forms a natural transformation
$\tau^{-1} : G \implies F$, and satisfies:
$$\tau \odot \tau^{-1} = \text{id}_F \quad \text{and} \quad \tau^{-1} \odot \tau = \text{id}_G$$

In monoidal category theory, the associator $\alpha$, left unitor $\lambda$, and right unitor $\rho$
are precisely natural isomorphisms of this kind.
-/

namespace Monoidal.NatTrans

open Monoidal.Primitive
open Monoidal.Functor
open Monoidal.Morphism

/-- A natural isomorphism between functors `F` and `G`: a natural transformation
whose components are two-sided isomorphisms in the codomain category. -/
structure NatIso {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D]
    (F G : C ⥤ D) where
  trans : F ⟹ G
  invTrans : G ⟹ F
  hom_inv_id : ∀ (X : C), trans.app X ≫ invTrans.app X = 𝟙 (F.obj X)
  inv_hom_id : ∀ (X : C), invTrans.app X ≫ trans.app X = 𝟙 (G.obj X)

scoped infix:50 " ≅_nat " => NatIso

/-- Given a natural transformation whose components are isomorphisms, the inverse components
automatically satisfy the naturality square. -/
theorem inv_naturality {C : Type u₁} [Quiver.{v₁} C] [HasId.{v₁} C] [HasComp.{v₁} C]
    {D : Type u₂} [Quiver.{v₂} D] [HasId.{v₂} D] [HasComp.{v₂} D] [IsAssociative.{v₂} D] [IsUnital.{v₂} D]
    {F G : C ⥤ D} (α : F ⟹ G) (invApp : (X : C) → (G.obj X ⟶ F.obj X))
    (h_left : ∀ X, α.app X ≫ invApp X = 𝟙 (F.obj X))
    (h_right : ∀ X, invApp X ≫ α.app X = 𝟙 (G.obj X)) :
    ∀ {X Y : C} (f : X ⟶ Y), G.map f ≫ invApp Y = invApp X ≫ F.map f := by
  intro X Y f
  have h1 : G.map f ≫ invApp Y = 𝟙 (G.obj X) ≫ (G.map f ≫ invApp Y) := by
    rw [IsLeftUnital.id_comp]
  rw [h1]
  rw [← h_right X]
  rw [IsAssociative.assoc (invApp X) (α.app X)]
  rw [← IsAssociative.assoc (α.app X) (G.map f) (invApp Y)]
  rw [← α.naturality f]
  rw [IsAssociative.assoc (F.map f) (α.app Y) (invApp Y)]
  rw [h_left Y]
  rw [IsRightUnital.comp_id]

end Monoidal.NatTrans
