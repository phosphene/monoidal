import Monoidal.Primitive
import Monoidal.Coherence

universe v u

/-!
# Monoidal.Category (Canonical Library Facade)

## Mathematical Role & Architecture
Under Phosphene Discrete Form Theory (DFT), the monolithic category records of legacy
frameworks are replaced by fine-grained atomic mixins:
- `Monoidal.Primitive.Category`: `Quiver` + `HasId` + `HasComp` + `IsAssociative` + `IsUnital`.
- `Monoidal.Coherence.MonoidalCategory`: `Category` + `HasTensor` + `HasAssociator` + `HasUnitors` + `HasPentagon` + `HasTriangle`.

This module acts as a canonical, zero-overhead facade re-exporting these kernel-verified
structures under the `Monoidal` namespace.
-/

namespace Monoidal

export Monoidal.Primitive (Quiver HasId HasComp IsAssociative IsLeftUnital IsRightUnital IsUnital Semicategory Magmoidal Category)
export Monoidal.Coherence (HasTensor HasAssociator HasUnitors HasPentagon HasTriangle MonoidalCategory)

end Monoidal
