import Monoidal.Primitive
import Monoidal.Coherence.Tensor

/-!
# Monoidal.Tactics.Tensor (Scoped Monoidal Tensor Normalizer)

Deterministic fixed-lemma normalizer for bifunctorial tensor laws (`tensor_id`,
`tensor_comp`) combined with category associativity and unitality.
-/

namespace Monoidal.Tactics.Tensor

/-- Normalizes associativity, identities, and tensor bifunctoriality (`tensor_id`, `tensor_comp`). -/
scoped macro "tensor_norm" : tactic =>
  `(tactic| simp only [
    Monoidal.Primitive.IsAssociative.assoc,
    Monoidal.Primitive.IsLeftUnital.id_comp,
    Monoidal.Primitive.IsRightUnital.comp_id,
    Monoidal.Coherence.tensor_id,
    Monoidal.Coherence.tensor_comp,
    Monoidal.Coherence.tensor_comp_id_left,
    Monoidal.Coherence.tensor_comp_id_right
  ])

end Monoidal.Tactics.Tensor
