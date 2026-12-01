#!/usr/bin/env zsh
# Builds the modules of the lists one at a time, in order, so that at most one Lean process runs:
# `scripts/check.sh` builds modules.txt (the engine), then each modules/<crate>.txt;
# `scripts/check.sh <crate>` builds modules/<crate>.txt alone. When the lists hold
# Shared.RustCore.Num, compares the shared models of Rust `core` with the vectors of the Rust
# standard library in tests/rustcore. Then refuses: `sorry`, an `axiom` declaration or
# `native_decide` in a public file; a public file that imports the private overlay; a public file
# missing from the lists. Then runs scripts/axioms.sh on the same lists.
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
if [ $rc -eq 0 ] && (( ${mods[(Ie)Shared.RustCore.Num]} )); then
  echo "== tests/rustcore" >> $log
  lake env lean --run tests/rustcore/Compare.lean tests/rustcore/vectors.tsv >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
  lake env lean --run tests/rustcore/CompareAdt.lean tests/rustcore/vectors_adt.tsv >> $log 2>&1 \
    || { echo "tests/rustcore: a shared model differs from the Rust vectors (see $log)"; rc=1; }
fi
files=(); for r in $roots; do files+=($r/**/*.lean(N)); done
missing=0
for f in $files; do m=${${f%.lean}//\//.}; (( ${mods[(Ie)$m]} )) || { echo "not in the module lists: $f"; missing=$((missing+1)); }; done
for m in $mods; do [ -f ${m//.//}.lean ] || { echo "no source for $m"; missing=$((missing+1)); }; done
bad=$(grep -nE '\bsorry\b|^[[:space:]]*axiom[[:space:]]|native_decide' $files | wc -l | tr -d ' ')
priv=$(grep -nE '^[[:space:]]*(public[[:space:]]+)?(meta[[:space:]]+)?import[[:space:]]+(all[[:space:]]+)?(Real|RealEquiv|RealSpec|Equiv|Model|Proofs|Instances|All1|E2|E3|P[0-9]+|PL|RX[A-E]|CP)(\.|$)' $files | wc -l | tr -d ' ')
echo "build exit=$rc forbidden=$bad private_imports=$priv files=${#files} modules=${#mods} missing=$missing seconds=$((SECONDS-start))"
[ $rc -eq 0 ] && [ "$bad" = 0 ] && [ "$priv" = 0 ] && [ $missing -eq 0 ] || exit 1
"${0:A:h}/axioms.sh" $lists
