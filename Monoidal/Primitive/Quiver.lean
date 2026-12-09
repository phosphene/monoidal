universe v u

/-!
# Monoidal.Primitive.Quiver (Directed Graphs / Quivers)

## Mathematical Specification
A quiver (directed multigraph) consists of:
- A collection of vertices (objects) `Obj : Type u`.
- For every pair of vertices `X Y : Obj`, a collection of directed edges (arrows) `Hom X Y : Type v`.

Crucially, a quiver carries **zero algebraic laws** and **zero composition operations**.
It is the absolute foundational data carrier for directed relationships.
-/

namespace Monoidal.Primitive

/-- Directed graph / quiver structure: objects and typed arrows without composition or laws. -/
class Quiver (Obj : Type u) : Type (max u (v + 1)) where
  Hom : Obj → Obj → Type v

scoped infixr:10 " ⟶ " => Quiver.Hom

end Monoidal.Primitive
