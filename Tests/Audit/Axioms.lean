import Lean

namespace Phosphene.Audit

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def auditAllDeclarations (env : Environment) (prefixName : Name) : CoreM (Nat × List (Name × Name)) := do
  let mut total := 0
  let mut forbiddenList : List (Name × Name) := []
  for (declName, _) in env.constants.map₁.toList do
    if prefixName.isPrefixOf declName then
      total := total + 1
      let axs ← collectAxioms declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          forbiddenList := (declName, ax) :: forbiddenList
  return (total, forbiddenList)

/-- Gate 4: Loads the compiled `Monoidal` `.olean` environment directly and
    verifies that every exported declaration uses only foundational axioms
    (propext, Classical.choice, Quot.sound). Strictly zero sorryAx, zero Lean.ofReduceBool. -/
def auditMonoidalAxioms : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Monoidal }] {}
  let ((total, forbiddenList), _) ← (auditAllDeclarations env `Monoidal).toIO { fileName := "", fileMap := default } { env := env }
  if !forbiddenList.isEmpty then
    let errs := forbiddenList.map (fun (d, ax) => s!"    - `{d}` depends on forbidden axiom `{ax}`")
    throw <| IO.userError s!"[GATE 4 FAIL] Forbidden axioms detected in Monoidal environment:\n{String.intercalate "\n" errs}"
  IO.println s!"  [PASS] Gate 4: Audited {total} declarations in compiled `Monoidal` environment. Axiom footprint strictly foundational."

end Phosphene.Audit
