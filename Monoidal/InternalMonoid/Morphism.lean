import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence
import Monoidal.InternalMonoid.Basic

universe v u

/-!
# Monoidal.InternalMonoid.Morphism (Morphisms of Internal Monoids)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §3, p. 171):
A morphism of monoids $f : \langle M, \mu, \eta \rangle \to \langle M', \mu', \eta' \rangle$
in a monoidal category $\mathcal{B}$ is an arrow $f : M \to M'$ in $\mathcal{B}$ that preserves
multiplication and units:
$$f \gg \mu' = (\mu \gg f) \quad \text{i.e.} \quad (f \otimes f) \gg \mu' = \mu \gg f$$
$$f \gg \eta' = \eta \quad \text{i.e.} \quad \eta \gg f = \eta'$$

In diagrammatic composition order ($f \gg g$):
- Multiplication preservation: `(f ⊗_hom f) ≫ M'.mul = M.mul ≫ f`
- Unit preservation: `M.unit ≫ f = M'.unit`
-/

namespace Monoidal.InternalMonoid

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- A morphism of internal monoids preserving multiplication and unit. -/
structure MonoidHom {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M M' : MonoidIn B) where
  hom : M.carrier ⟶ M'.carrier
  map_mul : (hom ⊗_hom hom) ≫ M'.mul = M.mul ≫ hom
  map_unit : M.unit ≫ hom = M'.unit

/-- Identity morphism of an internal monoid. -/
def MonoidHom.id {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    (M : MonoidIn B) : MonoidHom M M where
  hom := 𝟙 M.carrier
  map_mul := by
    rw [tensor_id]
    rw [IsLeftUnital.id_comp, IsRightUnital.comp_id]
  map_unit := by
    rw [IsRightUnital.comp_id]

/-- Composition of internal monoid morphisms. -/
def MonoidHom.comp {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B]
    {M1 M2 M3 : MonoidIn B}
    (f : MonoidHom M1 M2) (g : MonoidHom M2 M3) : MonoidHom M1 M3 where
  hom := f.hom ≫ g.hom
  map_mul := by
    -- ((f ≫ g) ⊗ (f ≫ g)) ≫ mul3 = mul1 ≫ (f ≫ g)
    rw [tensor_comp]
    rw [IsAssociative.assoc]
    rw [g.map_mul]
    rw [← IsAssociative.assoc (f.hom ⊗_hom f.hom)]
    rw [f.map_mul]
    rw [IsAssociative.assoc]
  map_unit := by
    rw [← IsAssociative.assoc]
    rw [f.map_unit]
    exact g.map_unit

end Monoidal.InternalMonoid
