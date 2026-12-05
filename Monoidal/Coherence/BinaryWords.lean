import Monoidal.Coherence.BinaryWords.Syntax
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
- `FreeCategory`: Construction of $\mathcal{W}$ with unique morphisms between words of equal length,
  and proof of `coherence_diagram_commutes`.
- `Evaluation`: Functorial substitution $w \mapsto w_b$ for any object $b$ in a monoidal category $\mathcal{B}$.
-/
