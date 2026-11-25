#!/usr/bin/env bash
# Builds every module (Lean's kernel checks every proof) and refuses escape hatches.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
bad=$(grep -rnE '\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\b|^\s*partial def\b|^\s*opaque\b' ColadaEngine --include='*.lean' | grep -vE '^\S+:[0-9]+:\s*(--|/-)' || true)
if [ -n "$bad" ]; then echo "escape hatch found:"; echo "$bad"; exit 1; fi
echo "check ok: build passed, no sorry, no axiom, no native_decide"
