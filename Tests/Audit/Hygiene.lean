import Lean

namespace Phosphene.Audit

def hasWord (text : String) (target : String) : Bool :=
  let tLen := target.length
  let chars := text.toList
  let rec loop (cs : List Char) (inWord : Bool) : Bool :=
    match cs with
    | [] => false
    | c :: rest =>
      if inWord then
        if c.isAlpha || c.isDigit || c == '_' || c == '\'' then
          loop rest true
        else
          loop rest false
      else
        if c.isAlpha || c.isDigit || c == '_' || c == '\'' then
          let sub := String.ofList (cs.take tLen)
          if sub == target then
            let after := cs.drop tLen
            match after with
            | [] => true
            | nextC :: _ =>
              if nextC.isAlpha || nextC.isDigit || nextC == '_' || nextC == '\'' then
                loop rest true
              else
                true
          else
            loop rest true
        else
          loop rest false
  loop chars false

/-- Gate 1: Verifies valid UTF-8 encoding and absence of stray control bytes
    and forbidden stubs across all `.lean` files without external shell scripts. -/
def auditSourceTree (root : System.FilePath) : IO Unit := do
  let mut count := 0
  for entry in (← root.walkDir) do
    if entry.extension == some "lean" then
      count := count + 1
      let bytes ← IO.FS.readBinFile entry
      match String.fromUTF8? bytes with
      | none =>
        throw <| IO.userError s!"[GATE 1 FAIL] Invalid UTF-8 sequence in {entry}"
      | some text =>
        -- Check for raw stubs in non-audit files
        if entry.fileName != some "Hygiene.lean" then
          if hasWord text (String.ofList ['s', 'o', 'r', 'r', 'y']) then
            throw <| IO.userError s!"[GATE 1 FAIL] Unsound stub detected in {entry}"
          if hasWord text (String.ofList ['a', 'd', 'm', 'i', 't']) then
            throw <| IO.userError s!"[GATE 1 FAIL] Unsound stub detected in {entry}"
        for c in text.toList do
          let val := c.val.toNat
          if val < 32 && val != 10 && val != 13 && val != 9 then
            throw <| IO.userError
              s!"[GATE 1 FAIL] Stray control character (0x{Nat.toDigits 16 val}) in {entry}"
  IO.println s!"  [PASS] Gate 1: Audited {count} files under `{root}` (valid UTF-8, zero control chars, clean source tree)."

end Phosphene.Audit
