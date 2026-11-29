#!/usr/bin/env bash
# chk.sh FAM... : #print axioms for each family's top theorem F1.Gen3.FAM.all, and a grep of the family's Lean
# sources for forbidden tokens. Run after build.sh. The recorded output of the author's run is chk/axioms3.txt.
set -u
cd "$(dirname "$0")"
f=chk/ax_run.lean; : > $f
for d in "$@"; do echo "import F1.Gen3.$d.Cases" >> $f; done
for d in "$@"; do echo "#check @F1.Gen3.$d.all" >> $f; echo "#print axioms F1.Gen3.$d.all" >> $f; done
lake env lean $f
for d in "$@"; do
  case $d in R228?) s=Round228 ;; E2*) s=Era2243 ;; End242?) s=End242 ;; EraU240R) s=EraU240 ;; *) s=$d ;; esac
  n=$(grep -lwE "sorry|native_decide|implemented_by|extern|axiom" F1/Fam/$s.lean F1/Gen3/$d/*.lean 2>/dev/null | wc -l | tr -d ' ')
  echo "forbidden-token files in F1/Fam/$s.lean + F1/Gen3/$d/: $n"
done
