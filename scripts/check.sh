#!/usr/bin/env zsh
# Builds the modules of the lists one at a time, in order, so that at most one Lean process runs:
# `scripts/check.sh` builds modules.txt (the engine), then each modules/<crate>.txt;
# `scripts/check.sh <crate>` builds modules/<crate>.txt alone. When the lists hold
# Shared.RustCore.Num, compares the shared models of Rust `core` with the vectors of the Rust
# standard library in tests/rustcore. Then scripts/scan.py reads the public files with comments
# and strings left out and refuses: `sorry`, `admit`, an `axiom` declaration, `native_decide`,
# `unsafe`, `implemented_by`, `extern`, a kernel-skipping option; an import from outside the
# allowlist (the roots of this repository, Aeneas, Mathlib, Lean's own); a theorem the axiom
# listing does not reach; a public file in no list, a listed module with no file, and lists that
# differ from scripts/expected/modules.txt. Then runs scripts/lint.sh (the file conventions) and
# scripts/axioms.sh on the same lists. First, scripts/coverage.py --check refuses a COVERAGE.md
# or a README.md census table that differs from coverage/census.tsv.
cd "${0:A:h}/.." || exit 2
python3 scripts/coverage.py --check || exit 1
if [ -n "$1" ]; then
  [ -f modules/$1.txt ] || { echo "no list modules/$1.txt"; exit 2; }
  lists=(modules/$1.txt); roots=(${(C)1})
else
  lists=(modules.txt modules/*.txt(N)); roots=(ColadaEngine Spec Props Interface Headline)
  for l in modules/*.txt(N); do roots+=(${(C)${l:t:r}}); done
fi
mods=(${(f)"$(cat $lists | grep -v '^#' | grep -v '^$')"})
start=$SECONDS; rc=0; log=.lake/check.log; mkdir -p .lake; : > $log
for m in $mods; do
  echo "== $m" >> $log
  lake build $m >> $log 2>&1 || { echo "build FAILED at $m (see $log)"; rc=1; break; }
done
if [ $rc -eq 0 ] && (( ${mods[(Ie)Shared.RustCore.Num]} )); then
  echo "== tests/rustcore" >> $log
  lake env lean --run tests/rustcore/Compare.lean tests/rustcore/vectors.tsv >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
  lake env lean --run tests/rustcore/CompareAdt.lean tests/rustcore/vectors_adt.tsv >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
fi
if [ $rc -eq 0 ] && (( ${mods[(Ie)Shared.RustCore.IterMut]} )); then
  lake env lean --run tests/rustcore/CompareIterMut.lean tests/rustcore/vectors_itermut.tsv \
    >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
fi
files=(); for r in $roots; do files+=($r/**/*.lean(N)); done
python3 scripts/scan.py --lists $lists --roots $roots -- $files > .lake/scan.log; src=$?
grep '^refused' .lake/scan.log | head -40
sh scripts/lint.sh > .lake/lint.log 2>&1; lint=$?
echo "build exit=$rc $(tail -1 .lake/scan.log) seconds=$((SECONDS-start))"
echo "$(tail -1 .lake/lint.log) (see .lake/lint.log)"
[ $rc -eq 0 ] && [ $src -eq 0 ] && [ $lint -eq 0 ] || exit 1
"${0:A:h}/axioms.sh" $lists
