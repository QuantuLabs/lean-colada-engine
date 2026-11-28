#!/usr/bin/env zsh
# Builds every module of modules.txt one at a time, in order, so that at most one Lean process
# runs. Then refuses: `sorry`, an `axiom` declaration or `native_decide` in a public file; a public
# file that imports the private overlay; a public file missing from modules.txt. Then runs
# scripts/axioms.sh.
cd "${0:A:h}/.." || exit 2
mods=(${(f)"$(grep -v '^#' modules.txt | grep -v '^$')"})
start=$SECONDS; rc=0; log=.lake/check.log; mkdir -p .lake; : > $log
for m in $mods; do
  echo "== $m" >> $log
  lake build $m >> $log 2>&1 || { echo "build FAILED at $m (see $log)"; rc=1; break; }
done
files=(ColadaEngine/**/*.lean(N) Spec/**/*.lean(N) Props/**/*.lean(N) Interface/**/*.lean(N) Headline/**/*.lean(N))
missing=0
for f in $files; do m=${${f%.lean}//\//.}; (( ${mods[(Ie)$m]} )) || { echo "not in modules.txt: $f"; missing=$((missing+1)); }; done
for m in $mods; do [ -f ${m//.//}.lean ] || { echo "no source for $m"; missing=$((missing+1)); }; done
bad=$(grep -nE '\bsorry\b|^[[:space:]]*axiom[[:space:]]|native_decide' $files | wc -l | tr -d ' ')
priv=$(grep -nE '^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?(Real|RealEquiv|RealSpec|Equiv|Model|Proofs|Instances)(\.|$)' $files | wc -l | tr -d ' ')
echo "build exit=$rc forbidden=$bad private_imports=$priv files=${#files} modules=${#mods} missing=$missing seconds=$((SECONDS-start))"
[ $rc -eq 0 ] && [ "$bad" = 0 ] && [ "$priv" = 0 ] && [ $missing -eq 0 ] || exit 1
"${0:A:h}/axioms.sh"
