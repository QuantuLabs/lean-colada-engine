#!/usr/bin/env zsh
# Links vendor/aeneas-lean, the path of the `aeneas` package in lakefile.toml, to the given
# directory: `backends/lean` of the Aeneas release nightly-2026.11.25-fb44cb4.
cd "${0:A:h}/.." || exit 2
[ $# -eq 1 ] && [ -f "$1/Aeneas.lean" ] && [ -f "$1/lakefile.lean" ] || {
  echo "usage: scripts/link-aeneas.sh <aeneas release>/backends/lean"; exit 2; }
mkdir -p vendor && ln -sfn "${1:A}" vendor/aeneas-lean && echo "vendor/aeneas-lean -> ${1:A}"
