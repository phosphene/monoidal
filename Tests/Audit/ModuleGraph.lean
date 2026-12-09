import Lean

namespace Phosphene.Audit

open Lean

private def hasPrefix (modName : Name) (prefixes : List Name) : Bool :=
  prefixes.any fun p => p.isPrefixOf modName

/-- Checks that `rootModule` transitively imports zero modules matching `forbidden`. -/
def auditImportBoundary (label : String) (rootModule : Name) (forbidden : List Name) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := rootModule }] {}
  let mods := env.allImportedModuleNames.toList
  let violations := mods.filter fun m => hasPrefix m forbidden
  if !violations.isEmpty then
    let list := String.intercalate "\n" (violations.map fun m => s!"    - `{m}`")
    throw <| IO.userError s!"[MODULE GRAPH FAIL] {label}: forbidden transitive imports:\n{list}"
  IO.println s!"  [PASS] ModuleGraph ({label}): audited {mods.length} transitive imports."

/-- Layer 1b: Enforces Tier I Ground isolation, upward-only tier DAG, and zero external deps in `Monoidal`. -/
def auditModuleGraph : IO Unit := do
  auditImportBoundary "Tier I Ground Isolation" `Monoidal.Ground
    [`Monoidal.Primitive, `Monoidal.Morphism, `Monoidal.Functor, `Monoidal.NatTrans,
     `Monoidal.Product, `Monoidal.Opposite, `Monoidal.Coherence, `Monoidal.InternalMonoid,
     `Monoidal.Action, `Monoidal.Limit, `Monoidal.Return, `Monoidal.Model,
     `Monoidal.Meta, `Monoidal.Tactics]
  auditImportBoundary "Core Tiers Free of Return/Model" `Monoidal.Limit
    [`Monoidal.Return, `Monoidal.Model]
  auditImportBoundary "Coherence Free of Higher/Model Tiers" `Monoidal.Coherence
    [`Monoidal.InternalMonoid, `Monoidal.Action, `Monoidal.Limit, `Monoidal.Return, `Monoidal.Model]
  auditImportBoundary "Monoidal Core Dependency Purity" `Monoidal
    [`Batteries, `Plausible, `Aesop, `Mathlib]

end Phosphene.Audit
