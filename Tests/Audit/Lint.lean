import Batteries.Tactic.Lint
import Monoidal

-- Layer 1e: Batteries static linters over the standalone `Monoidal` library.
#lint- only impossibleInstance nonClassInstance simpNF simpComm checkType synTaut unusedHavesSuffices in Monoidal
