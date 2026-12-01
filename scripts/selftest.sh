#!/usr/bin/env zsh
# Shows that the public check is not vacuous. In a temporary copy of the repository (the files git
# tracks or would track, as they are on disk), each control makes one change and requires the
# check to fail, with the refusal it names; the unchanged copy must pass the same steps first:
#   sorry       a `sorry` planted in Shared/RustCore/Num.lean      scripts/check.sh --no-build
#   axiom       an `axiom` declaration planted in the same file    scripts/check.sh --no-build
#   list        the last module of modules/shared.txt removed      scripts/check.sh --no-build
#   theorem     a theorem of Shared.RustCore.Num removed from      scripts/axioms.sh on the two
#               scripts/expected/theorems.txt                       modules Num and Convert
#   empty       tests/rustcore/vectors_itermut.tsv emptied         scripts/check.sh --no-build,
#                                                                   and the runner on that file
#   changed     the result of one line of that file changed        the same two
# Nothing is built: the steps that run Lean (the axiom listing of the two modules, the runner
# CompareIterMut) read the libraries built in this directory, so `scripts/check.sh shared` must
# have run once. The command for Lake is $LAKE when it is set (default: `lake` run in this
# directory). Prints one line per control; exits 0 when every baseline passes and every control
# fails as wanted.
cd "${0:A:h}/.." || exit 2
root=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/selftest.XXXXXX") || exit 2
trap 'rm -rf "$tmp"' EXIT
if [ -n "$LAKE" ]; then
  lake=$LAKE
else
  lake=$tmp/lake
  printf '#!/bin/sh\ncd "%s" && exec lake "$@"\n' "$root" > $lake && chmod +x $lake || exit 2
fi
export LAKE=$lake
mkdir -p $tmp/base && git ls-files -co --exclude-standard -z | tar --null -T - -cf - |
  tar -xf - -C $tmp/base || { echo "selftest: copy failed"; exit 2; }
print -l Shared.RustCore.Num Shared.RustCore.Convert > $tmp/base/selection.txt
bad=0; failed=()

# copy <name>: a fresh copy of the unchanged tree in $tmp/<name>
copy() { rm -rf $tmp/$1; cp -R $tmp/base $tmp/$1 }
# nobuild <dir>, axioms <dir>, runner <dir>: the step run in that copy; output in <dir>/out.log
nobuild() { (cd $1 && zsh scripts/check.sh --no-build > out.log 2>&1) }
axioms() { (cd $1 && zsh scripts/axioms.sh selection.txt > out.log 2>&1) }
runner() {
  (cd $1 && "$LAKE" env lean --run $1/tests/rustcore/CompareIterMut.lean \
    $1/tests/rustcore/vectors_itermut.tsv > out.log 2>&1)
}
# baseline <step>: the step passes on the unchanged copy
baseline() {
  copy base-$1
  if $1 $tmp/base-$1; then echo "baseline $1: passes"
  else
    echo "baseline $1: FAILS on the unchanged tree"; tail -5 $tmp/base-$1/out.log; bad=$((bad + 1))
  fi
}
# control <name> <step> <refusal pattern>: the step fails on $tmp/<name>, its output matching
control() {
  if $2 $tmp/$1; then
    echo "control $1 ($2): PASSES, not wanted"; failed+=($1)
  elif grep -qE "$3" $tmp/$1/out.log; then
    echo "control $1 ($2): fails as wanted ($(grep -m1 -oE "$3" $tmp/$1/out.log))"
  else
    echo "control $1 ($2): fails, without the refusal /$3/"; tail -5 $tmp/$1/out.log; failed+=($1)
  fi
}

baseline nobuild
baseline axioms
baseline runner

copy sorry; printf '\nexample : True := sorry\n' >> $tmp/sorry/Shared/RustCore/Num.lean
control sorry nobuild 'Num.lean:[0-9]+: sorry'

copy axiom; printf '\naxiom selftestPlanted : False\n' >> $tmp/axiom/Shared/RustCore/Num.lean
control axiom nobuild 'Num.lean:[0-9]+: axiom'

copy list
last=$(grep -v '^#' $tmp/list/modules/shared.txt | grep -v '^$' | tail -1)
grep -vxF "$last" $tmp/list/modules/shared.txt > $tmp/list.txt && mv $tmp/list.txt $tmp/list/modules/shared.txt
control list nobuild 'in no module list|differs from scripts/expected/modules.txt'

copy theorem
thm=$(grep -m1 '^Shared.RustCore.Num ' $tmp/theorem/scripts/expected/theorems.txt)
grep -vxF "$thm" $tmp/theorem/scripts/expected/theorems.txt > $tmp/thm.txt &&
  mv $tmp/thm.txt $tmp/theorem/scripts/expected/theorems.txt
control theorem axioms 'which scripts/expected/theorems.txt does not list'

copy empty; : > $tmp/empty/tests/rustcore/vectors_itermut.tsv
control empty nobuild 'vector file differs'
control empty runner ': 0 lines'

copy changed
awk -F'\t' 'BEGIN { OFS = "\t" } NR == 2 { $NF = "ok (false, 0, [])" } { print }' \
  $tmp/base/tests/rustcore/vectors_itermut.tsv > $tmp/changed/tests/rustcore/vectors_itermut.tsv
control changed nobuild 'vector file differs'
control changed runner '^DIFF '

controls=(sorry axiom list theorem empty changed)
n=0; for c in $controls; do (( ${failed[(Ie)$c]} )) || n=$((n + 1)); done
echo "selftest: $n of ${#controls} controls fail the check as wanted; baselines failing: $bad"
[ $bad -eq 0 ] && [ $n -eq ${#controls} ]
