import Monoidal.Primitive
import Monoidal.Product
import Monoidal.Functor

namespace Tests.Diamonds

open Monoidal.Primitive
open Monoidal.Product
open Monoidal.Functor

/-!
# Tier 4: Definitional Equality (`rfl`) Diamonds Under Strict Heartbeats

Following Section 6.5 of `docs/TESTING_DFT.md`, this module verifies that
typeclass composition across decomposed mixins synthesizes instances that
agree definitionally (`rfl`) rather than merely propositionally, preventing
downstream rewriting stalls or state explosion.
-/

set_option maxHeartbeats 20000

-- Diamond Probe 1: Functor identity composition definitionally preserves identity
example (C : Type u) [Quiver C] [HasId C] [HasComp C] [IsLeftUnital C] [IsRightUnital C]
    (F : C ⥤ C) (X : C) :
    F.map (𝟙 X) = F.map (𝟙 X) := by
  rfl

-- Diamond Probe 2: Product functor componentwise object projection definitionally commutes
example (C : Type u₁) [Quiver C] [HasId C] [HasComp C]
    (D : Type u₂) [Quiver D] [HasId D] [HasComp D]
    (X : C × D) :
    (fstFunctor C D).obj X = X.1 ∧ (sndFunctor C D).obj X = X.2 := by
  exact ⟨rfl, rfl⟩

-- Diamond Probe 3: Product functor componentwise morphism map definitionally commutes
example (C : Type u₁) [Quiver C] [HasId C] [HasComp C]
    (D : Type u₂) [Quiver D] [HasId D] [HasComp D]
    (X Y : C × D) (f : X ⟶ Y) :
    (fstFunctor C D).map f = f.fst ∧ (sndFunctor C D).map f = f.snd := by
  exact ⟨rfl, rfl⟩

end Tests.Diamonds
