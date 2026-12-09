#!/usr/bin/env bash
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export PATH="$ELAN_HOME/bin:$HOME/.elan/bin:/usr/local/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== [Layer 1/2] Build Monoidal Library & Tests (-DwarningAsError=true) ==="
lake build Monoidal Tests

echo "=== [Layers 1-4] Run Native Lake Test Driver (@[test_driver]) ==="
lake test
