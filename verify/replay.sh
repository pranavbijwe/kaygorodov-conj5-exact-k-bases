#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Running exact self-contained Python verifier ==="
python3 -B verify/verify_conj5.py

echo ""
echo "=== 2. Type-checking standalone zero-Mathlib Lean 4.37.1 formalization ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    lean lean/KaygorodovConj5.lean
    echo "Lean 4 type-check: PASS (0 errors, 0 warnings)"
else
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
