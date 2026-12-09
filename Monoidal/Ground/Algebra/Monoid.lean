universe u

/-!
# Monoidal.Ground.Algebra.Monoid (Tier I Unbundled Classical Monoid)

Zero category imports. Unbundled algebraic monoid and monoid homomorphisms,
serving as the Tier I ground target for Meserve returnability from `MonoidIn TypeObj`.
-/

namespace Monoidal.Ground.Algebra

/-- Unbundled classical monoid on a carrier type `M`. -/
class AlgMonoid (M : Type u) where
  mul : M → M → M
  one : M
  mul_assoc : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : M, mul one x = x
  mul_one : ∀ x : M, mul x one = x

/-- Structure-preserving homomorphism between algebraic monoids. -/
structure AlgMonoidHom (M N : Type u) [AlgMonoid M] [AlgMonoid N] where
  toFun : M → N
  map_mul : ∀ x y : M, toFun (AlgMonoid.mul x y) = AlgMonoid.mul (toFun x) (toFun y)
  map_one : toFun AlgMonoid.one = AlgMonoid.one

theorem AlgMonoidHom.ext {M N : Type u} [AlgMonoid M] [AlgMonoid N]
    {f g : AlgMonoidHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

def AlgMonoidHom.id (M : Type u) [AlgMonoid M] : AlgMonoidHom M M where
  toFun x := x
  map_mul _ _ := rfl
  map_one := rfl

def AlgMonoidHom.comp {M N K : Type u} [AlgMonoid M] [AlgMonoid N] [AlgMonoid K]
    (f : AlgMonoidHom M N) (g : AlgMonoidHom N K) : AlgMonoidHom M K where
  toFun x := g.toFun (f.toFun x)
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

instance : AlgMonoid Nat where
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

end Monoidal.Ground.Algebra
