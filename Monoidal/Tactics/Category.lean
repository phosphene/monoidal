import Lean.Elab.Tactic.Basic
import Monoidal.Primitive
import Monoidal.Morphism.IsoCancel
import Monoidal.Tactics.Core

/-!
# Monoidal.Tactics.Category (Scoped Categorical Normalizers & Iso Cancellation)

Deterministic, strictly `scoped` micro-tactics:
- `cat_assoc`: Fixed 3-lemma associativity & identity normalizer.
- `iso_cancel_left`: Closes `f = g` from local `e.hom ≫ f = e.hom ≫ g` (or `e.inv`) via `Iso.cancel_left`.
- `iso_cancel_right`: Closes `f = g` from local `f ≫ e.hom = g ≫ e.hom` (or `e.inv`) via `Iso.cancel_right`.
-/

namespace Monoidal.Tactics.Category

open Lean Meta Elab Tactic
open Monoidal.Tactics

/-- Fixed 3-lemma associativity and unitality normalizer (zero global `simp` sweeps). -/
scoped macro "cat_assoc" : tactic =>
  `(tactic| simp only [
    Monoidal.Primitive.IsAssociative.assoc,
    Monoidal.Primitive.IsLeftUnital.id_comp,
    Monoidal.Primitive.IsRightUnital.comp_id
  ])

/-- Closes `f = g` by finding a local hypothesis `e.hom ≫ f = e.hom ≫ g` (or `e.inv`)
    and directly applying `Iso.cancel_left` / `Iso.cancel_inv_left`. -/
scoped elab "iso_cancel_left" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, f, g) ← matchEq? target
    | throwError "PMA-CAT-001: `iso_cancel_left` expects an equality goal `f = g`, found `{target}`"
  for (fv, ty) in (← getUserLocalHyps) do
    if let some (_, lhs, rhs) ← matchEq? ty then
      if let (some (l1, l2), some (r1, r2)) := (← matchComp? lhs, ← matchComp? rhs) then
        if (← isDefEq l1 r1) && (← isDefEq l2 f) && (← isDefEq r2 g) then
          if let some (isoE, isInv) ← matchIsoMorph? l1 then
            let lem := if isInv then ``Monoidal.Morphism.Iso.cancel_inv_left
                       else ``Monoidal.Morphism.Iso.cancel_left
            let proof ← mkAppM lem #[isoE, mkFVar fv]
            goal.assign proof
            return
  throwError "PMA-CAT-002: `iso_cancel_left` found no local `e.hom ≫ {f} = e.hom ≫ {g}` hypothesis"

/-- Closes `f = g` by finding a local hypothesis `f ≫ e.hom = g ≫ e.hom` (or `e.inv`)
    and directly applying `Iso.cancel_right` / `Iso.cancel_inv_right`. -/
scoped elab "iso_cancel_right" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (_, f, g) ← matchEq? target
    | throwError "PMA-CAT-003: `iso_cancel_right` expects an equality goal `f = g`, found `{target}`"
  for (fv, ty) in (← getUserLocalHyps) do
    if let some (_, lhs, rhs) ← matchEq? ty then
      if let (some (l1, l2), some (r1, r2)) := (← matchComp? lhs, ← matchComp? rhs) then
        if (← isDefEq l2 r2) && (← isDefEq l1 f) && (← isDefEq r1 g) then
          if let some (isoE, isInv) ← matchIsoMorph? l2 then
            let lem := if isInv then ``Monoidal.Morphism.Iso.cancel_inv_right
                       else ``Monoidal.Morphism.Iso.cancel_right
            let proof ← mkAppM lem #[isoE, mkFVar fv]
            goal.assign proof
            return
  throwError "PMA-CAT-004: `iso_cancel_right` found no local `{f} ≫ e.hom = {g} ≫ e.hom` hypothesis"

end Monoidal.Tactics.Category
