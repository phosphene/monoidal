import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.Product
import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.BinaryWords.Syntax
import Monoidal.Coherence.BinaryWords.FreeCategory

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Evaluation (Object Evaluation and Functor Substitution)

## Conceptual Genealogy
In Saunders Mac Lane (*CWM* 1971, Chapter VII, §2, p. 166, Equation 1):
For any monoidal category $\mathcal{B}$ and any chosen object $b \in \mathcal{B}$,
there is an evaluation mapping on objects:
$$w \mapsto w_b$$
substituting $b$ into all the blanks $(-)$ of the word $w$:
$$(e_0)_b = e, \qquad (-)_b = b, \qquad (v \otimes w)_b = v_b \otimes w_b$$

Mac Lane's Theorem 1 asserts that this extends uniquely to a morphism of monoidal categories
$\mathcal{W} \to \mathcal{B}$, evaluating canonical arrows into composite natural isomorphisms.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Functor
open Monoidal.Product
open Monoidal.Coherence

/-- Recursive evaluation of a binary word on an object `b` of a monoidal category (Mac Lane CWM VII.2.1). -/
def evalObj {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b : B) : Word → B
  | .unit => 𝟙_M
  | .var => b
  | .tensor v w => evalObj b v ⊗ evalObj b w

/-- Evaluation preserves binary word tensor product definitionally. -/
theorem evalObj_tensor {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b : B) (v w : Word) : evalObj b (.tensor v w) = evalObj b v ⊗ evalObj b w := rfl

/-- Evaluation of the unit word yields the monoidal unit object. -/
theorem evalObj_unit {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b : B) : evalObj b .unit = 𝟙_M := rfl

/-- Evaluation of the generator variable yields the chosen object b. -/
theorem evalObj_var {B : Type u} [Quiver.{v} B] [HasId.{v} B] [HasComp.{v} B] [HasTensor.{v} B]
    (b : B) : evalObj b .var = b := rfl

end Monoidal.Coherence.BinaryWords
