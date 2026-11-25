#!/usr/bin/env bash
# Builds diff/ offline against ../colada-engine and writes diff/vectors/<module>.<function>.jsonl.
# Usage: scripts/diff-vectors.sh [--count N] [--only NAME] [--sample DIR]
set -euo pipefail
cd "$(dirname "$0")/.."
engine="$(cd .. && pwd)/colada-engine"
if [ ! -f "$engine/Cargo.toml" ]; then
  echo "colada-engine not found at $engine (clone it next to this repository)" >&2
  exit 1
fi
CARGO_NET_OFFLINE=true cargo build --release --offline --manifest-path diff/Cargo.toml
target="${CARGO_TARGET_DIR:-diff/target}"
"$target/release/colada-engine-vectors" "$@"
