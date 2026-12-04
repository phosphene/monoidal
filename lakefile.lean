import Lake
open Lake DSL

package «monoidal» where

@[default_target]
lean_lib Monoidal

@[test_driver]
lean_exe «test-runner» where
  root := `Monoidal.Test.Main

require batteries from git "https://github.com/leanprover-community/batteries" @ "v4.36.0"
require aesop from git "https://github.com/leanprover-community/aesop" @ "v4.36.0"
require plausible from git "https://github.com/leanprover-community/plausible" @ "v4.36.0"
