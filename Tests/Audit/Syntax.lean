import Lean

namespace Phosphene.Audit

open Lean

private def checkKeyedAttr {γ : Type} (label : String)
    (attr : KeyedDeclsAttribute γ) (baseEnv monEnv : Environment) : IO Unit := do
  let baseTbl := (attr.ext.getState baseEnv).table
  let monTbl := (attr.ext.getState monEnv).table
  let monPrefix : Name := `Monoidal
  let mut unscoped : List Name := []
  for (k, entries) in monTbl.toList do
    let baseCount := match baseTbl.find? k with
      | some es => es.length
      | none => 0
    if entries.length > baseCount then
      for e in entries do
        if monPrefix.isPrefixOf e.declName && !unscoped.contains e.declName then
          unscoped := e.declName :: unscoped
  if !unscoped.isEmpty then
    let list := String.intercalate "\n" (unscoped.map fun d => s!"    - `{d}`")
    throw <| IO.userError s!"[SYNTAX FAIL] Unscoped global {label} rules in Monoidal:\n{list}"

/-- Layer 1c: Audits the compiled `Monoidal` parser, macro, and elaborator tables to verify
    that importing `Monoidal` introduces ZERO unscoped global grammar/macro/elab rules
    into Lean's default Pratt parser tables (100% `scoped` / `local` lexical modularity). -/
def auditScopedSyntax : IO Unit := do
  initSearchPath (← findSysroot)
  let baseEnv ← importModules #[{ module := `Init }] {}
  let monEnv ← importModules #[{ module := `Monoidal }] {}
  let baseState := Parser.parserExtension.getState baseEnv
  let monState := Parser.parserExtension.getState monEnv
  let monPrefix : Name := `Monoidal
  let mut unscopedParsers : List Name := []
  let mut auditedCats := 0
  for (catName, cat) in monState.categories.toList do
    auditedCats := auditedCats + 1
    let baseKinds := match baseState.categories.find? catName with
      | some bc => bc.kinds.toList.map Prod.fst
      | none => []
    for (k, _) in cat.kinds.toList do
      if monPrefix.isPrefixOf k && !baseKinds.contains k then
        unscopedParsers := k :: unscopedParsers
  if !unscopedParsers.isEmpty then
    let list := String.intercalate "\n" (unscopedParsers.map fun k => s!"    - `{k}`")
    throw <| IO.userError
      s!"[SYNTAX FAIL] Unscoped global parser rules found in Monoidal:\n{list}"
  checkKeyedAttr "macro" Elab.macroAttribute baseEnv monEnv
  checkKeyedAttr "term-elab" Elab.Term.termElabAttribute baseEnv monEnv
  checkKeyedAttr "tactic-elab" Elab.Tactic.tacticElabAttribute baseEnv monEnv
  IO.println s!"  [PASS] Syntax: audited {auditedCats} parser categories + macro/term/tactic tables (0 unscoped global Monoidal rules)."

end Phosphene.Audit
