/-!
# Monoidal.Ground.Algebra.ZMod5 (Tier I Computable Field ℤ/5ℤ)

Zero category imports. Exact computable arithmetic in `ℤ/5ℤ`, used for the
non-symmetric `BraidedZMod` model (phase `2^{ab} mod 5`) and non-commutative `Mat2`.
-/

namespace Monoidal.Ground.Algebra

/-- Elements of the prime field `ℤ/5ℤ`. -/
structure ZMod5 where
  val : Nat
  isLt : val < 5
  deriving DecidableEq, Repr

namespace ZMod5

def ofNat (n : Nat) : ZMod5 := ⟨n % 5, Nat.mod_lt n (by decide)⟩
def zero : ZMod5 := ⟨0, by decide⟩
def one : ZMod5 := ⟨1, by decide⟩
def two : ZMod5 := ⟨2, by decide⟩
def add (a b : ZMod5) : ZMod5 := ofNat (a.val + b.val)
def mul (a b : ZMod5) : ZMod5 := ofNat (a.val * b.val)

def pow2 : Nat → ZMod5
  | 0 => one
  | n + 1 => mul two (pow2 n)

instance : OfNat ZMod5 n where ofNat := ofNat n
instance : Add ZMod5 where add := add
instance : Mul ZMod5 where mul := mul

theorem ext {a b : ZMod5} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

theorem add_assoc (a b c : ZMod5) : (a + b) + c = a + (b + c) := by
  cases a with | mk va ha => cases b with | mk vb hb => cases c with | mk vc hc =>
  apply ext; change ((va + vb) % 5 + vc) % 5 = (va + (vb + vc) % 5) % 5; omega

theorem zero_add (a : ZMod5) : (0 : ZMod5) + a = a := by
  cases a with | mk va ha => apply ext; change (0 + va) % 5 = va; omega

theorem add_zero (a : ZMod5) : a + (0 : ZMod5) = a := by
  cases a with | mk va ha => apply ext; change (va + 0) % 5 = va; omega

theorem add_comm (a b : ZMod5) : a + b = b + a := by
  cases a with | mk va ha => cases b with | mk vb hb =>
  apply ext; change (va + vb) % 5 = (vb + va) % 5; omega

theorem mul_assoc (a b c : ZMod5) : (a * b) * c = a * (b * c) := by
  cases a with | mk va ha => cases b with | mk vb hb => cases c with | mk vc hc =>
  apply ext
  change ((va * vb) % 5 * vc) % 5 = (va * ((vb * vc) % 5)) % 5
  have h1 : (va * vb) % 5 * vc % 5 = (va * vb * vc) % 5 := Nat.mod_mul_mod _ _ _
  have h2 : va * ((vb * vc) % 5) % 5 = (va * (vb * vc)) % 5 := Nat.mul_mod_mod _ _ _
  rw [h1, h2, Nat.mul_assoc]

theorem one_mul (a : ZMod5) : (1 : ZMod5) * a = a := by
  cases a with | mk va ha => apply ext; change (1 * va) % 5 = va; omega

theorem mul_one (a : ZMod5) : a * (1 : ZMod5) = a := by
  cases a with | mk va ha => apply ext; change (va * 1) % 5 = va; omega

theorem mul_comm (a b : ZMod5) : a * b = b * a := by
  cases a with | mk va ha => cases b with | mk vb hb =>
  apply ext; change (va * vb) % 5 = (vb * va) % 5; rw [Nat.mul_comm]

theorem mul_add (a b c : ZMod5) : a * (b + c) = a * b + a * c := by
  cases a with | mk va ha => cases b with | mk vb hb => cases c with | mk vc hc =>
  apply ext
  change (va * ((vb + vc) % 5)) % 5 = ((va * vb) % 5 + (va * vc) % 5) % 5
  rw [Nat.mul_mod_mod, Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.mul_add]

theorem add_mul (a b c : ZMod5) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem pow2_add (m n : Nat) : pow2 (m + n) = pow2 m * pow2 n := by
  induction m with
  | zero =>
    rw [Nat.zero_add, pow2]
    exact (one_mul (pow2 n)).symm
  | succ k ih =>
    rw [Nat.succ_add, pow2, ih]
    change two * (pow2 k * pow2 n) = (two * pow2 k) * pow2 n
    exact (mul_assoc two (pow2 k) (pow2 n)).symm

end ZMod5

end Monoidal.Ground.Algebra
