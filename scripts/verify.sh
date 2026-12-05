#!/usr/bin/env bash
set -euo pipefail

# Phosphene DFT verification gate (Native Lake 5.0 Orchestration)
# Zero external bash/grep text scraping; all gates driven via Lake.
if [ -d "/data/elan" ] && [ -z "${ELAN_HOME:-}" ]; then
  export ELAN_HOME="/data/elan"
fi
export PATH="$HOME/.elan/bin:/data/elan/bin:/usr/local/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== [Gate 2/4] Build Monoidal Library & Tests (-DwarningAsError=true) ==="
lake build Monoidal Tests

echo "=== [Gates 1, 3, 4] Run Native Lake Test Driver (@[test_driver]) ==="
lake test
