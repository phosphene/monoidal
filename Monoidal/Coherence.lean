import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Kelly
import Monoidal.Coherence.BinaryWords

universe v u

/-!
# Monoidal.Coherence (Mac Lane Chapter VII Monoidal Category Coherence)

## Conceptual Genealogy
- **Saunders Mac Lane (1963)**, *Natural Associativity and Commutativity*, Rice University Studies.
- **G. M. Kelly (1964)**, *On Mac Lane's condition for coherence of natural associativity*, Bull. AMS.
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §§1–2.

## Mathematical Structure
A monoidal category is assembled from atomic primitives and coherence layers:
1. `HasTensor`: Multiplication bifunctor `⊗ : B × B ⥤ B` and unit object `𝟙_M`.
2. `HasAssociator`: Associator natural isomorphism `α : a ⊗ (b ⊗ c) ≅ (a ⊗ b) ⊗ c`.
3. `HasUnitors`: Left and right unitor natural isomorphisms `λ : 𝟙_M ⊗ a ≅ a` and `ρ : a ⊗ 𝟙_M ≅ a`.
4. `HasPentagon`: Mac Lane's 5-cycle pentagon identity (VII.1.5).
5. `HasTriangle`: Mac Lane's triangular unit compatibility identity (VII.1.7).
6. `Kelly`: Kelly's 1964 reduction of redundant unit axioms.
7. `BinaryWords`: Mac Lane's syntactic free monoidal category $\mathcal{W}$, rank metric $\varrho(w)$,
   and coherence diagram commutativity (VII.2).
-/

namespace Monoidal.Coherence

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product

/-- Full Monoidal Category structure according to Mac Lane CWM VII.1. -/
class MonoidalCategory (B : Type u) extends
  Category.{v} B,
  HasTensor.{v} B,
  HasAssociator.{v} B,
  HasUnitors.{v} B,
  HasPentagon.{v} B,
  HasTriangle.{v} B

end Monoidal.Coherence
