#!/usr/bin/env bash
# Runs every Lean specification on the Rust vectors and compares the results (docs/DIFF.md).
# Usage: scripts/diff-check.sh [--count N]   (N vectors per function when they must be generated)
set -euo pipefail
cd "$(dirname "$0")/.."
count=20000
if [ "${1:-}" = "--count" ]; then count="$2"; fi
if ! ls diff/vectors/*.jsonl >/dev/null 2>&1; then
  scripts/diff-vectors.sh --count "$count"
fi
lake build diffcheck
.lake/build/bin/diffcheck diff/vectors
