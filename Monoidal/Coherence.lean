import Monoidal.Coherence.Tensor
import Monoidal.Coherence.Associator
import Monoidal.Coherence.Unitors
import Monoidal.Coherence.Pentagon
import Monoidal.Coherence.Triangle
import Monoidal.Coherence.Kelly
import Monoidal.Coherence.Basic
import Monoidal.Coherence.BinaryWords
import Monoidal.Coherence.Braiding
import Monoidal.Coherence.Symmetric

/-!
# Monoidal.Coherence (Mac Lane Chapter VII and XI Coherence Foundation)

This module gathers:
- `Monoidal.Coherence.Tensor`: Binary tensor product functor `⊗` and unit object `𝟙_M`.
- `Monoidal.Coherence.Associator`: Associator natural isomorphism `α`.
- `Monoidal.Coherence.Unitors`: Left `λ` and right `ρ` unitor natural isomorphisms.
- `Monoidal.Coherence.Pentagon`: Mac Lane's pentagonal coherence axiom.
- `Monoidal.Coherence.Triangle`: Triangular unit coherence axiom.
- `Monoidal.Coherence.Kelly`: Kelly's theorem showing second unitor triangle is redundant.
- `Monoidal.Coherence.Basic`: Canonical `MonoidalCategory` class unifying the mixins.
- `Monoidal.Coherence.BinaryWords`: Free monoidal category $\mathcal{W}$ and syntactic coherence.
- `Monoidal.Coherence.Braiding`: Braided monoidal categories and Joyal-Street hexagons (CWM XI.1).
- `Monoidal.Coherence.Symmetric`: Symmetric monoidal categories and symmetry laws (CWM VII.7 & XI.1).
-/
