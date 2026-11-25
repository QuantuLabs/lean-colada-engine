#!/usr/bin/env bash
# Replays the Percolator traces and checks the per-function vectors against the Lean model.
#   scripts/trace-check.sh DIR            check the vectors already in DIR
#   scripts/trace-check.sh DIR --generate  first write 20,000 trace steps into DIR (cargo, offline)
# `tracecheck` (native) runs the replay twice: the wt/g + wt/i dispatch, then the wt/h dispatch
# (crank, liquidation, warmup, funding, and its own copies of the touch/mark/warmup steps).
set -uo pipefail
cd "$(dirname "$0")/.."
dir="${1:-diff/vectors}"
if [ "${2:-}" = "--generate" ]; then
  CARGO_NET_OFFLINE=true cargo build --release --offline --manifest-path diff/Cargo.toml || exit 2
  "${CARGO_TARGET_DIR:-diff/target}/release/percolator-vectors" --out "$dir" --steps "${STEPS:-20000}" || exit 2
fi
lake build tracecheck || exit 2
.lake/build/bin/tracecheck "$dir"; a=$?
echo "trace-check: tracecheck exit=$a"
[ $a -eq 0 ]
