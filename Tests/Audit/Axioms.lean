import Lean

namespace Phosphene.Audit

open Lean

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def auditAllDeclarations (env : Environment) (prefixName : Name) :
    CoreM (Nat × List (Name × Name) × List Name) := do
  let mut total := 0
  let mut forbiddenList : List (Name × Name) := []
  let mut noncompList : List Name := []
  for (declName, _) in env.constants.map₁.toList do
    if prefixName.isPrefixOf declName then
      total := total + 1
      let axs ← collectAxioms declName
      for ax in axs do
        if !allowedAxioms.contains ax then
          forbiddenList := (declName, ax) :: forbiddenList
      if Lean.isNoncomputable env declName then
        noncompList := declName :: noncompList
  return (total, forbiddenList, noncompList)

/-- Layer 1d: Audits every `Monoidal` declaration for foundational axioms and 100% computability. -/
def auditMonoidalAxioms (enforceComputable : Bool := true) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Monoidal }] {}
  let ((total, forbiddenList, noncompList), _) ←
    (auditAllDeclarations env `Monoidal).toIO { fileName := "", fileMap := default } { env := env }
  if !forbiddenList.isEmpty then
    let errs := forbiddenList.map fun (d, ax) => s!"    - `{d}` depends on forbidden axiom `{ax}`"
    throw <| IO.userError s!"[AXIOMS FAIL] Forbidden axioms detected in Monoidal:\n{String.intercalate "\n" errs}"
  if enforceComputable && !noncompList.isEmpty then
    let errs := noncompList.map fun d => s!"    - `{d}` is noncomputable"
    throw <| IO.userError s!"[COMPUTABILITY FAIL] Noncomputable declarations in Monoidal:\n{String.intercalate "\n" errs}"
  IO.println s!"  [PASS] Axioms: audited {total} declarations in compiled `Monoidal` environment (0 forbidden axioms, {noncompList.length} noncomputable)."

end Phosphene.Audit
