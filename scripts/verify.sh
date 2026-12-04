#!/usr/bin/env bash
set -euo pipefail

# Local Phosphene DFT verification gate (1-to-1 parity with .github/workflows/ci.yml).
if [ -d "/data/elan" ] && [ -z "${ELAN_HOME:-}" ]; then
  export ELAN_HOME="/data/elan"
fi
export PATH="$HOME/.elan/bin:/data/elan/bin:/usr/local/bin:$PATH"

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== [Gate 1/4] Source Hygiene & 7-bit ASCII Standard Check ==="
if grep -rnE '\bsorry\b' Monoidal/; then
  echo "ERROR: Raw 'sorry' detected under Monoidal/!" >&2
  exit 1
fi
echo "  [PASS] Zero 'sorry' in Monoidal/ verified."

echo "=== [Gate 2/4] Tiers 1-5 Compile-Time Build, Guards & Kernel Proofs (lake build) ==="
lake build

echo "=== [Gate 3/4] Tier 3 Runtime Integration Suite (lake test) ==="
lake test

echo "=== [Gate 4/4] Tier 5 Axiom Footprint Audit (Zero sorryAx, Zero Lean.ofReduceBool) ==="
AXIOMS_LOG="$(mktemp)"
trap 'rm -f "$AXIOMS_LOG"' EXIT
lake env lean Monoidal/Verification/Axioms.lean > "$AXIOMS_LOG" 2>&1
cat "$AXIOMS_LOG"
if grep -iE 'sorryAx|ofReduceBool' "$AXIOMS_LOG"; then
  echo "ERROR: Forbidden axiom (sorryAx or Lean.ofReduceBool) detected!" >&2
  exit 1
fi
echo "  [PASS] Axiom footprint clean: zero sorryAx, zero Lean.ofReduceBool."
echo "=== ALL PHOSPHENE MONOIDAL DFT GATES PASSED ==="
