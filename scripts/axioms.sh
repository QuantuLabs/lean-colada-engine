#!/usr/bin/env zsh
# Runs `#print axioms` on every theorem of the public modules of the given lists (by default
# modules.txt, then each modules/<crate>.txt), in two Lean processes run one after the other (the
# plain modules, then the `module` files). scripts/axlist.py then parses the reports: it refuses an
# axiom other than propext, Classical.choice and Quot.sound, a theorem of
# scripts/expected/theorems.txt (for the selected modules) with no report, a report of a theorem
# that file does not list, listings that do not cover exactly the selected modules, and any error.
# A missing or empty list, a failed listing and a failed log step stop the check. The command for
# Lake is $LAKE when it is set (default `lake`).
cd "${0:A:h}/.." || exit 2
lake=${LAKE:-lake}
lists=($@); [ ${#lists} -eq 0 ] && lists=(modules.txt modules/*.txt(N))
for l in $lists; do [ -s $l ] || { echo "axioms: list $l missing or empty"; exit 2; }; done
mods=(${(f)"$(cat $lists | grep -v '^#' | grep -v '^$')"})
[ ${#mods} -gt 0 ] || { echo "axioms: no module selected"; exit 2; }
out=$PWD/.lake/axioms; mkdir -p $out || exit 2
rm -f $out/Plain.lean $out/Module.lean $out/Plain.log $out/Module.log $out/all.log $out/report.log
print -l $mods > $out/selection.txt || exit 2
plain=(); modf=()
for m in $mods; do
  [ -f ${m//.//}.lean ] || { echo "axioms: no file for $m"; exit 2; }
  if grep -q '^module$' ${m//.//}.lean; then modf+=($m); else plain+=($m); fi
done
python3 scripts/axlist.py plain $plain > $out/Plain.lean || { echo "axioms: listing failed"; exit 1; }
python3 scripts/axlist.py module $modf > $out/Module.lean || { echo "axioms: listing failed"; exit 1; }
start=$SECONDS; rc=0
for g in Plain Module; do
  if grep -q '^import ' $out/$g.lean; then
    "$lake" env lean $out/$g.lean > $out/$g.log 2>&1 || rc=1
  else
    : > $out/$g.log
  fi
done
n=$(cat $out/Plain.lean $out/Module.lean | grep -c '^#print axioms')
# One line per message: Lean wraps a long axiom list onto lines that start with a space.
awk '/^ /{printf " %s", $0; next} {if (NR > 1) print ""; printf "%s", $0} END {print ""}' \
  $out/Plain.log $out/Module.log > $out/all.log || { echo "axioms: log step failed"; exit 1; }
python3 scripts/axlist.py report $out/all.log scripts/expected/theorems.txt $out/selection.txt \
  $out/Plain.lean $out/Module.lean > $out/report.log; prc=$?
grep '^refused' $out/report.log | head -40
echo "lean exit=$rc theorems=$n $(tail -1 $out/report.log) seconds=$((SECONDS-start))"
[ $rc -eq 0 ] && [ $prc -eq 0 ]
