#!/bin/sh
# all.sh : anchor.py on the 45 census walls (q,p from t10_misfits/misfit_table.jsonl; L1 wall q=46 p=24 from T17). Run from the project root.
.venv/bin/python -I - <<'PY' > ${TMPDIR:-/tmp}/walls.txt
import json
for l in open("m11/t10_misfits/misfit_table.jsonl"):
    r=json.loads(l)
    if r["grp"]!="wall": continue
    S=r["S1"]; n=r["n"]
    if (S,n) in (([4,9,14],11),([2,4,6,8,13,14],9)): continue
    q,p=r["q"],r["p"]
    if q is None: q,p=46,24
    print(",".join(map(str,S)),n,q,p)
PY
while read S n q p; do nice .venv/bin/python -I m11/t21_glue/anchor.py $S $n $q $p; echo; done < ${TMPDIR:-/tmp}/walls.txt
