#!/bin/sh
# Lists every Rust item of the engine and the Lean declaration that cites it.
# Usage: scripts/coverage.sh [path to colada-engine] [Lean root, default ColadaEngine]
# Writes docs/COVERAGE.md; exit code 1 when an item has no Lean counterpart.
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
rust=${1:-$here/../colada-engine}
lean=${2:-$here/ColadaEngine}
out=${COVERAGE_OUT:-$here/docs/COVERAGE.md}
exec python3 -I "$here/scripts/coverage/coverage.py" "$rust" "$lean" "$out"
