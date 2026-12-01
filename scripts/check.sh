#!/usr/bin/env zsh
# Builds the modules of the lists one at a time, in order, so that at most one Lean process runs:
# `scripts/check.sh` builds modules.txt (the engine), then each modules/<crate>.txt;
# `scripts/check.sh <crate>` builds modules/<crate>.txt alone. Then refuses: `sorry`, an `axiom`
# declaration or `native_decide` in a public file; a public file that imports a module outside
# Lean, Std, Mathlib, Aeneas and the libraries of this repository; a public file missing from the
# lists. Then runs scripts/lint.sh (the file conventions) and scripts/axioms.sh on the same lists.
cd "${0:A:h}/.." || exit 2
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
files=(); for r in $roots; do files+=($r/**/*.lean(N)); done
missing=0
for f in $files; do m=${${f%.lean}//\//.}; (( ${mods[(Ie)$m]} )) || { echo "not in the module lists: $f"; missing=$((missing+1)); }; done
for m in $mods; do [ -f ${m//.//}.lean ] || { echo "no source for $m"; missing=$((missing+1)); }; done
bad=$(grep -nE '\bsorry\b|^[[:space:]]*axiom[[:space:]]|native_decide' $files | wc -l | tr -d ' ')
priv=$(grep -hE '^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]' $files |
  grep -vE 'import[[:space:]]+(all[[:space:]]+)?(Init|Std|Lean|Mathlib|Aeneas|ColadaEngine|Spec|Props|Interface|Headline|Shared)(\.[^[:space:]]+)?[[:space:]]*$' |
  wc -l | tr -d ' ')
sh scripts/lint.sh > .lake/lint.log 2>&1; lint=$?
echo "build exit=$rc forbidden=$bad private_imports=$priv files=${#files} modules=${#mods} missing=$missing seconds=$((SECONDS-start))"
echo "$(tail -1 .lake/lint.log) (see .lake/lint.log)"
[ $rc -eq 0 ] && [ "$bad" = 0 ] && [ "$priv" = 0 ] && [ $missing -eq 0 ] && [ $lint -eq 0 ] || exit 1
"${0:A:h}/axioms.sh" $lists
