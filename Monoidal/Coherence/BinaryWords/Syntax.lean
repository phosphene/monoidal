universe u

/-!
# Monoidal.Coherence.BinaryWords.Syntax (Mac Lane's Binary Words and Rank)

## Conceptual Genealogy
In Saunders Mac Lane (*Categories for the Working Mathematician*, 1971, Chapter VII, §2,
"Coherence", pp. 165–166), a coherence theorem asserts that "every diagram commutes".
Mac Lane establishes that the vertices of formal diagrams are iterated formal tensor products
of a placeholder variable $(-)$ and the empty word $e_0$:
- "A binary word of length 0 is the symbol $e_0$ (the empty word)."
- "A binary word of length 1 is the symbol $(-)$ (the variable or placeholder)."
- "If $v$ and $w$ are binary words of lengths $m$ and $n$, then $v \otimes w = (v) \otimes (w)$
  is a binary word of length $m + n$."

### Mac Lane's Rank Metric
To prove that all sequences of associators converge to a canonical normal form, Mac Lane defines
the **rank** $\varrho(w)$ of a binary word recursively (CWM VII.2, p. 166):
$$\varrho(e_0) = 0, \quad \varrho(-) = 0$$
$$\varrho(v \otimes w) = \varrho(v) + \varrho(w) + \text{length}(w) - 1 \quad (\text{for } \text{length}(w) \ge 1)$$

Mac Lane observes: "$\varrho(w) = 0$ means that all pairs of parentheses in $w$ start at the front"
(i.e., fully left-associated normal form: $(\dots((x_1 \otimes x_2) \otimes x_3)\dots \otimes x_n)$).
Every application of the associator $\alpha : a \otimes (b \otimes c) \to (a \otimes b) \otimes c$
strictly decreases this rank metric!
-/

namespace Monoidal.Coherence.BinaryWords

/-- Inductive syntax of formal binary words (Mac Lane CWM VII.2, p. 165). -/
inductive Word : Type 0 where
  | unit : Word                -- e₀ (empty word)
  | var : Word                 -- (-) (generator variable / placeholder)
  | tensor : Word → Word → Word -- v ⊗ w
  deriving DecidableEq, Repr

/-- Length of a binary word (number of variable occurrences). -/
def length : Word → Nat
  | .unit => 0
  | .var => 1
  | .tensor v w => length v + length w

/-- Mac Lane's rank metric ϱ(w) measuring distance from fully left-associated normal form. -/
def rank : Word → Nat
  | .unit => 0
  | .var => 0
  | .tensor v w =>
    let base := rank v + rank w
    let l_w := length w
    if l_w = 0 then base else base + (l_w - 1)

/-- Canonical left-associated normal form w^(n) of length n (Mac Lane CWM VII.2, p. 166). -/
def leftNormalForm : Nat → Word
  | 0 => .unit
  | 1 => .var
  | n + 2 => .tensor (leftNormalForm (n + 1)) .var

/-- Theorem: The canonical left-associated normal form has rank 0. -/
theorem leftNormalForm_rank_zero (n : Nat) : rank (leftNormalForm n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp [leftNormalForm]
      dsimp [rank]
      rw [ih]
      dsimp [length]

end Monoidal.Coherence.BinaryWords
