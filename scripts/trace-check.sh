#!/usr/bin/env bash
# Replays the Percolator traces and checks the per-function vectors against the Lean model.
#   scripts/trace-check.sh DIR            check the vectors already in DIR
#   scripts/trace-check.sh DIR --generate  first write 20,000 trace steps into DIR (cargo, offline)
# Part 1: `tracecheck` (native) runs the wt/g + wt/i model: every vector file and every op it has.
# Part 2: the wt/h model (crank, liquidation, warmup, funding) cannot share an environment with
# Fees/Utilities yet, so the same replay runs it through the interpreter.
set -uo pipefail
cd "$(dirname "$0")/.."
dir="${1:-diff/vectors}"
if [ "${2:-}" = "--generate" ]; then
  CARGO_NET_OFFLINE=true cargo build --release --offline --manifest-path diff/Cargo.toml || exit 2
  "${CARGO_TARGET_DIR:-diff/target}/release/percolator-vectors" --out "$dir" --steps "${STEPS:-20000}" || exit 2
fi
lake build tracecheck ColadaEngine.DiffPercolator.OpsH || exit 2
echo "== tracecheck (wt/g + wt/i)"
.lake/build/bin/tracecheck "$dir"; a=$?
echo "== wt/h (interpreted)"
lake env lean --run ColadaEngine/DiffPercolator/RunH.lean "$dir"; b=$?
echo "trace-check: tracecheck exit=$a wt/h exit=$b"
[ $a -eq 0 ] && [ $b -eq 0 ]
