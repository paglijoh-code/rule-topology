#!/bin/bash
# positive and negative controls on wall 2 (rows 0..40000, insertion at row 36000, D = 3000, scan to D-Q). From the repo root.
C() { nice .venv/bin/python -I m11/t296_census/census.py "$@"; }
O=m11/t296_census/data
C run 2 40000 154 --D 3000 --wfull --out $O/ctl_F3.jsonl --insert hit_F_w55_p11_t0_b8.txt@1150 --insert hit_F_w68_p22_t0_b0.txt@1766 --insert hit_F_w55_p33_t1_b8.txt@2382 >/dev/null
C run 2 40000 154 --D 3000 --wfull --out $O/ctl_R.jsonl --insert hit_R_w27_p11_t0_b2.txt@597 >/dev/null
C run 2 40000 154 --D 3000 --wfull --out $O/ctl_L.jsonl --insert hit_L_w32_p11_t0_b5.txt@183 >/dev/null
C run 2 40000 154 --D 3000 --wfull --out $O/ctl_none.jsonl >/dev/null
