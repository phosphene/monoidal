import Monoidal.Ground.Word
import Monoidal.Coherence.BinaryWords.Path
import Monoidal.Coherence.BinaryWords.Coherence

universe v u

/-!
# Monoidal.Coherence.BinaryWords.Normalize (Computable Syntactic Normalizer)

Constructs a computable syntactic path `toLeftNormal w : WordPath w (leftNormalForm (length w))`
for every binary word `w`, plus the computable canonical coherence isomorphism `coherenceIso`.
-/

namespace Monoidal.Coherence.BinaryWords

open Monoidal.Ground.Word
open Monoidal.Primitive
open Monoidal.Morphism
open Monoidal.Coherence

/-- Appends `leftNormalForm m` and `leftNormalForm n` syntactically to `leftNormalForm (m + n)`. -/
def concatNormal : (m n : Nat) → WordPath (.tensor (leftNormalForm m) (leftNormalForm n)) (leftNormalForm (m + n))
  | m, 0 => .rightUnitor (leftNormalForm m)
  | 0, 1 => .leftUnitor .var
  | m + 1, 1 => .id (.tensor (leftNormalForm (m + 1)) .var)
  | m, n + 2 =>
    .comp (.assoc (leftNormalForm m) (leftNormalForm (n + 1)) .var)
          (.tensor (concatNormal m (n + 1)) (.id .var))

/-- Computable syntactic normalization path `w ⟶ leftNormalForm (length w)`. -/
def toLeftNormal : (w : Word) → WordPath w (leftNormalForm (length w))
  | .unit => .id .unit
  | .var => .id .var
  | .tensor u v =>
    .comp (.tensor (toLeftNormal u) (toLeftNormal v))
          (concatNormal (length u) (length v))

/-- Computable syntactic coherence path between any two words of equal length. -/
def canonicalPath {v w : Word} (h : length v = length w) : WordPath v w :=
  .comp (toLeftNormal v) (h ▸ (toLeftNormal w).symm)

/-- Computable canonical coherence isomorphism `evalObj b v ≅ evalObj b w` in any `MonoidalCategory`. -/
def coherenceIso {B : Type u} [Category.{v} B] [HasTensor.{v} B]
    [HasAssociator.{v} B] [HasUnitors.{v} B] [HasPentagon.{v} B] [HasTriangle.{v} B]
    (b : B) {v w : Word} (h : length v = length w) : Iso B (evalObj b v) (evalObj b w) where
  hom := evalPath b (canonicalPath h)
  inv := evalPath b (canonicalPath h.symm)
  hom_inv_id := mac_lane_coherence b (.comp (canonicalPath h) (canonicalPath h.symm)) (.id v)
  inv_hom_id := mac_lane_coherence b (.comp (canonicalPath h.symm) (canonicalPath h)) (.id w)

end Monoidal.Coherence.BinaryWords
