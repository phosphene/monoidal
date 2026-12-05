import Monoidal.Primitive.Quiver
import Monoidal.Primitive.Identity
import Monoidal.Primitive.Composition
import Monoidal.Primitive.Associativity
import Monoidal.Primitive.Unitality

universe v u

/-!
# Monoidal.Primitive (Facade and Core Syntheses)

## Mathematical Architecture
This module synthesizes the atomic primitives into canonical intermediate stages:
1. `Quiver`: Objects and typed arrows (data).
2. `Magmoidal`: Quiver + `HasComp` (operational arrow chaining without laws).
3. `Semicategory`: Quiver + `HasComp` + `IsAssociative` (associative composition, no identities).
4. `UnitalQuiver`: Quiver + `HasId` (identities, no composition).
5. `Category`: Quiver + `HasId` + `HasComp` + `IsAssociative` + `IsUnital` (full category).

Every intermediate layer can be inspected, tested, and reasoned about independently.
-/

namespace Monoidal.Primitive

/-- A magmoidal structure (quiver with composition operation, no laws). -/
class Magmoidal (Obj : Type u) extends Quiver.{v} Obj, HasComp.{v} Obj

/-- A semicategory: quiver with associative composition (no identities required). -/
class Semicategory (Obj : Type u) extends Quiver.{v} Obj, HasComp.{v} Obj, IsAssociative.{v} Obj

/-- A category: semicategory equipped with two-sided unital identities. -/
class Category (Obj : Type u) extends
  Quiver.{v} Obj,
  HasId.{v} Obj,
  HasComp.{v} Obj,
  IsAssociative.{v} Obj,
  IsUnital.{v} Obj

end Monoidal.Primitive
