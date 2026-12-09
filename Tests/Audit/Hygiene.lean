import Lean

namespace Phosphene.Audit

/-- Audits a single Lean source file for valid UTF-8, zero control chars, and optional line cap. -/
private def auditSingleFile (entry : System.FilePath) (maxLines : Option Nat) : IO Unit := do
  let bytes ← IO.FS.readBinFile entry
  match String.fromUTF8? bytes with
  | none =>
    throw <| IO.userError s!"[HYGIENE FAIL] Invalid UTF-8 sequence in {entry}"
  | some text =>
    for c in text.toList do
      let val := c.val.toNat
      if val < 32 && val != 10 && val != 13 && val != 9 then
        throw <| IO.userError
          s!"[HYGIENE FAIL] Stray control character (0x{Nat.toDigits 16 val}) in {entry}"
    if let some cap := maxLines then
      let lineCount := (text.splitOn "\n").length
      let effective := if text.endsWith "\n" then lineCount - 1 else lineCount
      if effective > cap then
        throw <| IO.userError
          s!"[HYGIENE FAIL] {entry} has {effective} lines (exceeds micro-module cap of {cap})."

/-- Layer 1a: Audits all `.lean` files under `root` (and optional root facade `<root>.lean`). -/
def auditSourceTree (root : System.FilePath) (maxLines : Option Nat := none) : IO Unit := do
  let mut count := 0
  let facade : System.FilePath := s!"{root}.lean"
  if ← facade.pathExists then
    count := count + 1
    auditSingleFile facade maxLines
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      count := count + 1
      auditSingleFile entry maxLines
  let capMsg := match maxLines with
    | some cap => s!", all <= {cap} lines"
    | none => ""
  IO.println s!"  [PASS] Hygiene: audited {count} files under `{root}` (valid UTF-8, zero control chars{capMsg})."

end Phosphene.Audit
