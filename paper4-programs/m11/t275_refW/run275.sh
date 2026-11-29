#!/bin/bash
# T275: run nv275.py on F1, G4 and COMP walls, one table per process, sequentially. From the repo root.
cd "$(dirname "$0")/../.."
while read S n; do
  f=m11/t275_refW/runs/nv_${S//,/-}_n$n.log
  /usr/bin/time -l nice .venv/bin/python -I m11/t275_refW/nv275.py $S $n ${A:-110000} ${D:-7000} 2 > $f 2>&1
done <<'W'
1,2,11,12 11
2,3,4,9,11 9
2,4,10,12 10
1,2,8,12 12
1,2,5,8,12 12
4,5,6,11,12 5
1,2,5,6,11,12 11
1,4,6,7,11,12 7
W
