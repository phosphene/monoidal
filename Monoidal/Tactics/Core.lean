import Lean.Elab.Tactic.Basic

/-!
# Monoidal.Tactics.Core (Lightweight Local-Context MetaM Utilities)

Imports strictly `Lean.Elab.Tactic.Basic` (never full `import Lean`).
Provides bounded local-context inspection and structural expression matchers for
deterministic Phosphene micro-tactics.
-/

namespace Monoidal.Tactics

open Lean Meta Elab Tactic

/-- Returns non-implementation-detail local hypotheses `(fvarId, instantiatedType)`. -/
def getUserLocalHyps : MetaM (Array (FVarId × Expr)) := do
  let lctx ← getLCtx
  let mut out : Array (FVarId × Expr) := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      out := out.push (ldecl.fvarId, ← instantiateMVars ldecl.type)
  return out

/-- Matches an equality expression `a = b`, returning `(ty, a, b)`. -/
def matchEq? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let e ← instantiateMVars e
  if let some res := e.eq? then
    return some res
  let e ← whnfR e
  return e.eq?

/-- Matches `HasComp.comp f g`, returning `(f, g)` without unfolding `HasComp.comp`. -/
def matchComp? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity `Monoidal.Primitive.HasComp.comp 8 then
    return some (e.getArg! 6, e.getArg! 7)
  return none

/-- Matches `Iso.hom e` or `Iso.inv e`, returning `(isoExpr, isInv)`. -/
def matchIsoMorph? (e : Expr) : MetaM (Option (Expr × Bool)) := do
  let e ← instantiateMVars e
  if e.isAppOfArity `Monoidal.Morphism.Iso.hom 7 then
    return some (e.getArg! 6, false)
  if e.isAppOfArity `Monoidal.Morphism.Iso.inv 7 then
    return some (e.getArg! 6, true)
  return none

end Monoidal.Tactics
