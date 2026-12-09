import Monoidal.Morphism.Iso
import Monoidal.Morphism.IsoCancel
import Monoidal.Morphism.Mono
import Monoidal.Morphism.Epi

/-!
# Monoidal.Morphism (Morphism Classes and Invertibility)

This module provides atomic morphism characterizations:
- `Iso`: Two-sided invertibility (`hom ≫ inv = 𝟙`, `inv ≫ hom = 𝟙`).
- `IsMono`: Post-composition left-cancellation (`g ≫ f = h ≫ f → g = h`).
- `IsEpi`: Pre-composition right-cancellation (`f ≫ g = f ≫ h → g = h`).
-/
