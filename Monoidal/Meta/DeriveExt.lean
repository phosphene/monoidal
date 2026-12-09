import Lean.Elab.Deriving.Basic
import Lean.Meta.Check
import Lean.Meta.Tactic.Subst
import Lean.Meta.Tactic.Refl

/-!
# Monoidal.Meta.DeriveExt (Opt-In Micro-Generator for Morphism Extensionality)

Single-responsibility `deriving` handler (`deriving HomExt`) synthesizing a deterministic
`<Struct>.ext` theorem for structures with one data field and propositional law fields.
Runs every generated expression through `instantiateMVars` and `Meta.check` before `addDecl`.
-/

namespace Monoidal.Meta

open Lean Meta Elab Command

/-- Marker class enabling opt-in `deriving HomExt` on morphism/carrier structures. -/
class HomExt (α : Sort u) : Prop where

private def mkStructExt (structName : Name) : TermElabM Unit := do
  let env ← getEnv
  let some info := getStructureInfo? env structName
    | throwError "PMA-META-001: `deriving HomExt` requires a structure, found `{structName}`"
  let some (.inductInfo indVal) := env.find? structName
    | throwError "PMA-META-002: `{structName}` is not an inductive structure"
  let lvls := indVal.levelParams.map Level.param
  forallTelescopeReducing indVal.type fun params _ => do
    let sTy := mkAppN (mkConst structName lvls) params
    let mut dataFields : Array Name := #[]
    for fn in info.fieldNames do
      let projName := structName ++ fn
      let some ci := env.find? projName | continue
      let pTy ← instantiateForall ci.type params
      let pRes ← forallTelescopeReducing pTy fun _ body => isProp body
      if !pRes then dataFields := dataFields.push fn
    if hsz : dataFields.size != 1 then
      throwError "PMA-META-003: `deriving HomExt` expects 1 non-Prop data field on `{structName}`, found {dataFields.size}"
    else
      let fieldName := dataFields[0]'(by simp at hsz; omega)
      withLocalDecl `f .implicit sTy fun f =>
      withLocalDecl `g .implicit sTy fun g => do
        let projF ← mkProjection f fieldName
        let projG ← mkProjection g fieldName
        let hTy ← mkEq projF projG
        withLocalDecl `h .default hTy fun h => do
          let eqFG ← mkEq f g
          let mvar ← mkFreshExprMVar eqFG
          let m1 ← mvar.mvarId!.cases f.fvarId!
          let some sg1 := m1[0]? | throwError "PMA-META-004: unexpected cases split on `f`"
          let m2 ← sg1.mvarId.cases g.fvarId!
          let some sg2 := m2[0]? | throwError "PMA-META-005: unexpected cases split on `g`"
          let gSub := sg2.mvarId
          gSub.withContext do
            let mut hFVar := h.fvarId!
            for ld in (← getLCtx) do
              if ld.userName == `h then hFVar := ld.fvarId
            let gAfter ← Lean.Meta.subst gSub hFVar
            gAfter.refl
          let rawVal ← mkLambdaFVars (params ++ #[f, g, h]) (← instantiateMVars mvar)
          let bodyTy ← mkForallFVars #[f, g, h] eqFG
          let rawTy ← mkForallFVars (binderInfoForMVars := .implicit) params bodyTy
          -- Mark structure parameters implicit so `S.ext h` infers them automatically
          let rec makeParamsImplicit (k : Nat) (e : Expr) : Expr :=
            match k, e with
            | 0, e => e
            | k + 1, .forallE n d b _ => .forallE n d (makeParamsImplicit k b) .implicit
            | _, e => e
          let val ← instantiateMVars rawVal
          let ty ← instantiateMVars (makeParamsImplicit params.size rawTy)
          Meta.check val
          let extName := structName ++ `ext
          addDecl <| .thmDecl {
            name := extName
            levelParams := indVal.levelParams
            type := ty
            value := val
          }

def deriveHomExtHandler (declNames : Array Name) : CommandElabM Bool := do
  for n in declNames do
    liftTermElabM (mkStructExt n)
  return true

initialize registerDerivingHandler ``HomExt deriveHomExtHandler

end Monoidal.Meta
