#!/usr/bin/env zsh
# The public check. `scripts/check.sh` checks modules.txt (the engine) and every
# modules/<crate>.txt, and needs modules.txt and modules/shared.txt to exist and be non-empty;
# `scripts/check.sh <crate>` checks modules/<crate>.txt alone (its build targets and axiom listing;
# the census, vector, scan and lint steps are the common ones). In order:
# 1. scripts/coverage.py --check: refuses a COVERAGE.md or a README.md census table that differs
#    from coverage/census.tsv.
# 2. The vector files of tests/rustcore must have the digests of scripts/expected/vectors.sha256.
# 3. scripts/scan.py: a lexical scan of every Lean file under the roots (the whole repository for
#    the full check) and of the runners tests/rustcore/Compare*.lean (see scripts/scan.py).
# 4. scripts/lint.sh: the file conventions.
# 5. Builds the listed modules one Lake target invocation at a time, in list order; a build log
#    line "declaration uses 'sorry'" fails the check.
# 6. When the lists hold Shared.RustCore.Num (resp. Shared.RustCore.IterMut), runs the runners on
#    the vectors: each prints every line where the model differs from the Rust result and exits 1
#    at the end when a line differs, names a function without a model, or the file has no line.
# 7. scripts/axioms.sh on the same lists.
# `scripts/check.sh --no-build [<crate>]` runs steps 1 to 4 only. The command for Lake is $LAKE
# when it is set (default `lake`).
cd "${0:A:h}/.." || exit 2
lake=${LAKE:-lake}
build=1; [ "$1" = --no-build ] && { build=0; shift; }
runners=(tests/rustcore/Compare.lean tests/rustcore/CompareAdt.lean tests/rustcore/CompareIterMut.lean)
mkdir -p .lake || exit 2
python3 scripts/coverage.py --check || exit 1
if [ -n "$1" ]; then
  [ -s modules/$1.txt ] || { echo "no list modules/$1.txt, or it is empty"; exit 2; }
  lists=(modules/$1.txt); roots=(${(C)1})
else
  for l in modules.txt modules/shared.txt; do
    [ -s $l ] || { echo "the full check needs $l: missing or empty"; exit 2; }
  done
  lists=(modules.txt modules/*.txt(N)); roots=(.)
fi
mods=(${(f)"$(cat $lists | grep -v '^#' | grep -v '^$')"})
[ ${#mods} -gt 0 ] || { echo "no module in $lists"; exit 2; }
start=$SECONDS; rc=0
shasum -a 256 -c scripts/expected/vectors.sha256 > .lake/vectors.log 2>&1; vec=$?
[ $vec -eq 0 ] || echo "tests/rustcore: a vector file differs from scripts/expected/vectors.sha256"
python3 scripts/scan.py --lists $lists --roots $roots --runners $runners > .lake/scan.log; src=$?
grep '^refused' .lake/scan.log | head -40
sh scripts/lint.sh > .lake/lint.log 2>&1; lint=$?
echo "vectors exit=$vec scan: $(tail -1 .lake/scan.log)"
echo "$(tail -1 .lake/lint.log) (see .lake/lint.log)"
[ $vec -eq 0 ] && [ $src -eq 0 ] && [ $lint -eq 0 ] || exit 1
[ $build -eq 1 ] || exit 0
log=.lake/check.log; : > $log
for m in $mods; do
  echo "== $m" >> $log
  "$lake" build $m >> $log 2>&1 || { echo "build FAILED at $m (see $log)"; rc=1; break; }
done
if [ $rc -eq 0 ] && grep -q "declaration uses 'sorry'" $log; then
  echo "build: a declaration uses 'sorry' (see $log)"; rc=1
fi
compare() {
  echo "== $1 $2" >> $log
  "$lake" env lean --run $PWD/$1 $PWD/$2 >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
}
if [ $rc -eq 0 ] && (( ${mods[(Ie)Shared.RustCore.Num]} )); then
  compare tests/rustcore/Compare.lean tests/rustcore/vectors.tsv
  compare tests/rustcore/CompareAdt.lean tests/rustcore/vectors_adt.tsv
fi
if [ $rc -eq 0 ] && (( ${mods[(Ie)Shared.RustCore.IterMut]} )); then
  compare tests/rustcore/CompareIterMut.lean tests/rustcore/vectors_itermut.tsv
fi
echo "build exit=$rc seconds=$((SECONDS-start))"
[ $rc -eq 0 ] || exit 1
"${0:A:h}/axioms.sh" $lists
