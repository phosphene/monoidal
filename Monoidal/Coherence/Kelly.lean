import Monoidal.Coherence.Kelly.Helpers
import Monoidal.Coherence.Kelly.RightUnitorTensor
import Monoidal.Coherence.Kelly.LeftUnitorTensor
import Monoidal.Coherence.Kelly.UnitCoherence

/-!
# Monoidal.Coherence.Kelly (Kelly's 1964 Redundancy Reductions — Facade)

Proves all three of G. M. Kelly's (1964) unit coherence theorems for any `MonoidalCategory`:
- `kelly_right_unitor_tensor`: `α_{a,b,I} ≫ ρ_{a⊗b} = 𝟙 a ⊗ ρ_b`
- `kelly_left_unitor_tensor`: `α_{I,b,c} ≫ (λ_b ⊗ 𝟙 c) = λ_{b⊗c}`
- `kelly_unit_coherence`: `λ_I = ρ_I`
-/
