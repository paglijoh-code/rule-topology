#!/bin/bash
# usage: runall.sh A  (runs the 30 T292 walls + wall 1 at Q=1050, two at a time, from the repo root)
A=${1:-200000}
cd "$(dirname "$0")/../.."
.venv/bin/python -I - <<'PY' > m11/t296_census/data/jobs_$A.txt
import json
W = json.load(open("m11/t292_nfscan/walls.json"))
for k, v in sorted(W.items(), key=lambda kv: int(kv[0])):
    if v["scanQ"] is not None: print(k, v["scanQ"])
print(1, 1050)
PY
cat m11/t296_census/data/jobs_$A.txt | xargs -P ${NPAR:-2} -L 1 sh -c 'nice .venv/bin/python -I m11/t296_census/census.py run $0 '$A' $1 > /dev/null 2>> m11/t296_census/data/err_'$A'.txt; echo done $0 $1'
