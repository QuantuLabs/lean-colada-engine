#!/usr/bin/env zsh
# Runs `#print axioms` on every theorem of the public modules of the given lists (by default
# modules.txt, then each modules/<crate>.txt), in two Lean processes run one after the other (the
# plain modules, then the `module` files), and refuses any axiom other than propext,
# Classical.choice and Quot.sound, and any error.
cd "${0:A:h}/.." || exit 2
lists=($@); [ ${#lists} -eq 0 ] && lists=(modules.txt modules/*.txt(N))
mods=(${(f)"$(cat $lists | grep -v '^#' | grep -v '^$')"})
out=.lake/axioms; mkdir -p $out
plain=(); modf=()
for m in $mods; do
  if grep -q '^module$' ${m//.//}.lean; then modf+=($m); else plain+=($m); fi
done
python3 scripts/axlist.py plain $plain > $out/Plain.lean
python3 scripts/axlist.py module $modf > $out/Module.lean
start=$SECONDS; rc=0
for g in Plain Module; do
  lake env lean $out/$g.lean > $out/$g.log 2>&1 || rc=1
done
n=$(cat $out/Plain.lean $out/Module.lean | grep -c '^#print axioms')
# One line per message: Lean wraps a long axiom list onto lines that start with a space.
awk '/^ /{printf " %s", $0; next} {if (NR > 1) print ""; printf "%s", $0} END {print ""}' \
  $out/Plain.log $out/Module.log > $out/all.log
seen=$(grep -cE "depends on axioms|does not depend on any axioms" $out/all.log)
bad=$(grep -E "depends on axioms" $out/all.log |
  grep -vE "\[(propext|Classical\.choice|Quot\.sound)(, +(propext|Classical\.choice|Quot\.sound))*\]" | wc -l | tr -d ' ')
err=$(grep -cE ":[0-9]+:[0-9]+: error" $out/all.log)
echo "lean exit=$rc theorems=$n printed=$seen nonstandard=$bad errors=$err seconds=$((SECONDS-start))"
[ $rc -eq 0 ] && [ "$n" = "$seen" ] && [ "$bad" = 0 ] && [ "$err" = 0 ]
