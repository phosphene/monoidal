import Monoidal.Ground.Algebra.ZMod5

/-!
# Monoidal.Ground.Algebra.Mat2 (Tier I Non-Commutative 2×2 Matrices over ℤ/5ℤ)

Zero category imports. Computable associative, unital, non-commutative 2×2 matrix monoid.
-/

namespace Monoidal.Ground.Algebra

/-- 2×2 matrix over `ZMod5`. -/
structure Mat2 where
  a00 : ZMod5
  a01 : ZMod5
  a10 : ZMod5
  a11 : ZMod5
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩

def mul (x y : Mat2) : Mat2 where
  a00 := x.a00 * y.a00 + x.a01 * y.a10
  a01 := x.a00 * y.a01 + x.a01 * y.a11
  a10 := x.a10 * y.a00 + x.a11 * y.a10
  a11 := x.a10 * y.a01 + x.a11 * y.a11

private theorem zero_mul (a : ZMod5) : (0 : ZMod5) * a = 0 := by
  cases a with | mk va ha => apply ZMod5.ext; change (0 * va) % 5 = 0; simp

private theorem mul_zero (a : ZMod5) : a * (0 : ZMod5) = 0 := by
  rw [ZMod5.mul_comm]; exact zero_mul a

private theorem entry_assoc (p q r s t u v w : ZMod5) :
    (p * r + q * t) * v + (p * s + q * u) * w =
    p * (r * v + s * w) + q * (t * v + u * w) := by
  simp only [ZMod5.add_mul, ZMod5.mul_add, ZMod5.mul_assoc]
  rw [ZMod5.add_assoc, ← ZMod5.add_assoc (q * (t * v)) (p * (s * w)),
      ZMod5.add_comm (q * (t * v)) (p * (s * w)),
      ZMod5.add_assoc (p * (s * w)), ← ZMod5.add_assoc]

theorem mul_assoc (x y z : Mat2) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  dsimp [mul]
  congr 1 <;> exact entry_assoc _ _ _ _ _ _ _ _

theorem id_mul (x : Mat2) : mul id x = x := by
  cases x; dsimp [mul, id]
  simp only [ZMod5.one_mul, zero_mul, ZMod5.add_zero, ZMod5.zero_add]

theorem mul_id (x : Mat2) : mul x id = x := by
  cases x; dsimp [mul, id]
  simp only [ZMod5.mul_one, mul_zero, ZMod5.add_zero, ZMod5.zero_add]

/-- Concrete witness that `Mat2.mul` is non-commutative (`E00 * E01 ≠ E01 * E00`). -/
def e00 : Mat2 := ⟨1, 0, 0, 0⟩
def e01 : Mat2 := ⟨0, 1, 0, 0⟩

theorem not_comm : mul e00 e01 ≠ mul e01 e00 := by decide

end Mat2

end Monoidal.Ground.Algebra
