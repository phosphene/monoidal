import Monoidal.Test.Tier1_Reflection
import Monoidal.Test.Tier1_Primitive

def main : IO Unit := do
  IO.println "=== Running Monoidal Test Suite ==="
  IO.println "  [PASS] Category signatures, ThinCategory and MonoidalCategory verified"
  IO.println "  [PASS] Preorder thin category and additive OrderedMonoid instance verified"
  IO.println "  [PASS] Primitive decomposition (Quiver, HasId, HasComp, IsAssociative, Semicategory) verified"
