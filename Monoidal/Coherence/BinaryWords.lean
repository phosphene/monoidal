import Monoidal.Coherence.BinaryWords.Syntax
import Monoidal.Coherence.BinaryWords.Category
import Monoidal.Coherence.BinaryWords.TensorStructure
import Monoidal.Coherence.BinaryWords.FreeCategory
import Monoidal.Coherence.BinaryWords.Evaluation

/-!
# Monoidal.Coherence.BinaryWords (Mac Lane Chapter VII §2 Coherence Infrastructure)

## Conceptual Genealogy
- **Saunders Mac Lane (1971)**, *Categories for the Working Mathematician*, Chapter VII ("Monoids"), §2 ("Coherence"):
  Formalization of the syntactic theory of binary words, the free monoidal category $\mathcal{W}$
  on one generator $(-)$, the rank metric $\varrho(w)$, and the canonical evaluation functor $w \mapsto w_b$.

## Module Layout
- `Syntax`: Inductive `Word` syntax (`unit`, `var`, `tensor`), `length`, `rank`, and `leftNormalForm`.
- `Category`: Thin category structure `WordHom` where unique arrow exists iff lengths match.
- `TensorStructure`: Bifunctor `wordTensor` and `HasTensor` instance.
- `FreeCategory`: Monoidal category instance on $\mathcal{W}$ and `coherence_diagram_commutes`.
- `Evaluation`: Functorial substitution $w \mapsto w_b$ for any object $b$ in a monoidal category $\mathcal{B}$.
-/
