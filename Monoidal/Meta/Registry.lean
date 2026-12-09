import Lean.ScopedEnvExtension

/-!
# Monoidal.Meta.Registry (Compact Serializable Scoped Environment Extension)

Stores semantic normalization metadata as compact `(Name × NormDomain)` keys in a
`SimpleScopedEnvExtension` (never caching heavy `Expr` graphs), keeping `.olean`
serialization fast, idempotent, and incremental across imports.
-/

namespace Monoidal.Meta

open Lean

/-- Domain tag identifying a bounded deterministic normalizer pass. -/
inductive NormDomain where
  | catAssoc
  | tensorNorm
  | ordMap
  deriving BEq, Repr, Inhabited

/-- Compact, serializable registry entry (`Name` + domain tag only). -/
structure NormEntry where
  declName : Name
  domain : NormDomain
  deriving BEq, Repr, Inhabited

initialize monoidalNormExt : SimpleScopedEnvExtension NormEntry (Array NormEntry) ←
  registerSimpleScopedEnvExtension {
    name := `monoidalNormExt
    initial := #[]
    addEntry := fun arr entry => if arr.contains entry then arr else arr.push entry
  }

/-- Registers a declaration name under `domain` in the current lexical scope. -/
def registerNormDecl (declName : Name) (domain : NormDomain)
    (kind : AttributeKind := .scoped) : CoreM Unit := do
  modifyEnv fun env => monoidalNormExt.addEntry env ⟨declName, domain⟩
  let _ := kind
  pure ()

/-- Retrieves all active declaration names registered for `domain` in the current scope. -/
def getNormDecls (domain : NormDomain) : CoreM (Array Name) := do
  let entries := monoidalNormExt.getState (← getEnv)
  return entries.filterMap fun e => if e.domain == domain then some e.declName else none

end Monoidal.Meta
