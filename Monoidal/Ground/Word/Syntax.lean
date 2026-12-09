/-!
# Monoidal.Ground.Word.Syntax (Tier I Binary Words & Mac Lane's Rank Metric)

Zero category imports. Formal binary words (Mac Lane *CWM* VII.2, pp. 165–166),
word length, Mac Lane's rank metric ϱ(w), and canonical left-associated normal forms.
-/

namespace Monoidal.Ground.Word

/-- Inductive syntax of formal binary words (Mac Lane CWM VII.2, p. 165). -/
inductive Word : Type 0 where
  | unit : Word
  | var : Word
  | tensor : Word → Word → Word
  deriving DecidableEq, Repr

/-- Length of a binary word (number of generator variable occurrences). -/
def length : Word → Nat
  | .unit => 0
  | .var => 1
  | .tensor v w => length v + length w

/-- Mac Lane's rank metric ϱ(w) measuring distance from left-associated normal form. -/
def rank : Word → Nat
  | .unit => 0
  | .var => 0
  | .tensor v w =>
    let base := rank v + rank w
    let lw := length w
    if lw = 0 then base else base + (lw - 1)

/-- Canonical left-associated normal form `w^(n)` of length `n`. -/
def leftNormalForm : Nat → Word
  | 0 => .unit
  | 1 => .var
  | n + 2 => .tensor (leftNormalForm (n + 1)) .var

/-- `leftNormalForm n` has exact length `n`. -/
theorem leftNormalForm_length (n : Nat) : length (leftNormalForm n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change length (leftNormalForm (m + 1)) + 1 = m + 2
      omega

/-- `leftNormalForm n` always has Mac Lane rank 0. -/
theorem leftNormalForm_rank_zero (n : Nat) : rank (leftNormalForm n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      change (if (1 : Nat) = 0 then rank (leftNormalForm (m + 1)) + 0
        else rank (leftNormalForm (m + 1)) + 0 + (1 - 1)) = 0
      rw [ih]; rfl

/-- Reassociation `a ⊗ (b ⊗ c) ↦ (a ⊗ b) ⊗ c` strictly decreases rank whenever `b, c` are non-empty. -/
theorem rank_assoc_lt (a b c : Word) (hb : 0 < length b) (hc : 0 < length c) :
    rank (.tensor (.tensor a b) c) < rank (.tensor a (.tensor b c)) := by
  have hbc : length (.tensor b c) = length b + length c := rfl
  simp only [rank, hbc]
  split <;> split <;> split <;> omega

end Monoidal.Ground.Word
