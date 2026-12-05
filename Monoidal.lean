import Monoidal.Primitive
import Monoidal.Morphism
import Monoidal.Functor
import Monoidal.NatTrans
import Monoidal.Product
import Monoidal.Coherence
import Monoidal.InternalMonoid
import Monoidal.Action
import Monoidal.Simplicial
import Monoidal.Category
import Monoidal.Preorder
import Monoidal.Opposite
import Monoidal.Limit

/-!
# Monoidal (Root Library Facade)

Formalized monoidal category theory and special limits in Lean 4:
- `Monoidal.Primitive`: Atomic categorical primitives (Quiver, HasId, HasComp, IsAssociative, IsUnital, Semicategory).
- `Monoidal.Morphism`: Invertibility and cancellation (Iso, IsMono, IsEpi).
- `Monoidal.Functor`: Prefunctors, Semifunctors, Functors, and functorial composition.
- `Monoidal.NatTrans`: Natural transformations, vertical/horizontal composition, and the Godement Interchange 2-calculus.
- `Monoidal.Product`: Product categories, Bifunctors, and Mac Lane factorization.
- `Monoidal.Coherence`: Mac Lane Chapter VII Monoidal Categories (HasTensor, HasAssociator, HasUnitors, HasPentagon, HasTriangle, Kelly, BinaryWords).
- `Monoidal.InternalMonoid`: Mac Lane Chapter VII §3 Internal Monoids (MonoidIn B, MonoidHom, Category (MonoidIn B), Forgetful Functor).
- `Monoidal.Action`: Mac Lane Chapter VII §4 Actions and Modules (LeftAction, RightAction, LeftActionHom, Category (LeftAction M), Regular representations).
- `Monoidal.Simplicial`: Mac Lane Chapter VII §5 The Simplicial Category Δ (SimplicialHom, delta, sigma, simplicial identities, ordinal addition bifunctor, universal monoid).
- `Monoidal.Category`: Unified Category signatures, natural isomorphisms, and legacy MonoidalCategory facade.
- `Monoidal.Preorder`: Thin categories, preorders, and ordered monoids.
- `Monoidal.Opposite`: Opposite categories (Cᵒᵖ, op, unop, OpHom).
- `Monoidal.Limit`: Mac Lane Chapter IX Special Limits (Filtered categories, Dinatural transformations, Wedges, Ends, Coends).
-/
