/-!
# Monoidal.Ground.Ordinal.OrdMap (Tier I Monotone Maps Between Finite Ordinals)

Zero category imports. Weakly monotone functions `Fin m → Fin n` with decidable equality,
composition, identity, and associativity/unitality laws.
-/

namespace Monoidal.Ground.Ordinal

/-- A weakly monotone function between finite ordinals `Fin m → Fin n`. -/
structure OrdMap (m n : Nat) where
  toFun : Fin m → Fin n
  monotone : ∀ (i j : Fin m), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

theorem OrdMap.ext {m n : Nat} : ∀ {f g : OrdMap m n},
    (∀ i : Fin m, f.toFun i = g.toFun i) → f = g
  | ⟨f, hf⟩, ⟨g, hg⟩, h => by
    have : f = g := funext h
    subst this; rfl

/-- Computable decidable equality on `OrdMap m n` via pointwise check on `Fin m`. -/
def ordMapEqAux {m n : Nat} (f g : OrdMap m n) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | k + 1, hk =>
    (f.toFun ⟨k, hk⟩ == g.toFun ⟨k, hk⟩) && ordMapEqAux f g k (Nat.le_of_succ_le hk)

theorem ordMapEqAux_true {m n : Nat} (f g : OrdMap m n) (k : Nat) (hk : k ≤ m) :
    ordMapEqAux f g k hk = true ↔ ∀ i : Fin m, i.val < k → f.toFun i = g.toFun i := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro _; rfl
  | succ k ih =>
    simp only [ordMapEqAux, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨hEq, hRest⟩ i hi
      by_cases hlt : i.val < k
      · exact (ih (Nat.le_of_succ_le hk)).mp hRest i hlt
      · have heqIdx : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
        subst heqIdx; exact hEq
    · intro hall
      exact ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k),
             (ih (Nat.le_of_succ_le hk)).mpr fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

instance {m n : Nat} : DecidableEq (OrdMap m n) := fun f g =>
  if h : ordMapEqAux f g m (Nat.le_refl m) = true then
    isTrue (OrdMap.ext fun i => (ordMapEqAux_true f g m (Nat.le_refl m)).mp h i i.isLt)
  else
    isFalse fun heq => h ((ordMapEqAux_true f g m (Nat.le_refl m)).mpr fun i _ => by rw [heq])

instance {m n : Nat} : BEq (OrdMap m n) where
  beq f g := ordMapEqAux f g m (Nat.le_refl m)

def OrdMap.id (n : Nat) : OrdMap n n where
  toFun i := i
  monotone _ _ h := h

def OrdMap.comp {m n k : Nat} (f : OrdMap m n) (g : OrdMap n k) : OrdMap m k where
  toFun i := g.toFun (f.toFun i)
  monotone i j h := g.monotone _ _ (f.monotone i j h)

theorem OrdMap.comp_assoc {m n k l : Nat} (f : OrdMap m n) (g : OrdMap n k) (h : OrdMap k l) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  OrdMap.ext fun _ => rfl

theorem OrdMap.id_comp {m n : Nat} (f : OrdMap m n) : (OrdMap.id m).comp f = f :=
  OrdMap.ext fun _ => rfl

theorem OrdMap.comp_id {m n : Nat} (f : OrdMap m n) : f.comp (OrdMap.id n) = f :=
  OrdMap.ext fun _ => rfl

/-- Canonical isomorphism `OrdMap m n` from `m = n`. -/
def OrdMap.cast {m n : Nat} (h : m = n) : OrdMap m n where
  toFun i := ⟨i.val, h ▸ i.isLt⟩
  monotone _ _ hle := hle

end Monoidal.Ground.Ordinal
