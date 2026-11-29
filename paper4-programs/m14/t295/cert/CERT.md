# T295 certificate (fresh code)

Command: `nice -n 10 .venv/bin/python -I m14/t295/cert/cert.py`

```
CHECK1 P global solution: PASS -- R: violations 0, least d-period 77, least a-period 11; L: violations 0, least d-period 77, least a-period 11; F: violations 0, least d-period 14, least a-period 11
CHECK2 margins: PASS -- R: margin mismatches 0 of 528; L: margin mismatches 0 of 528; F: margin mismatches 0 of 528
CHECK3 band differs: PASS -- R: band cols 3002..3028, differing cells 58 of 297, rows differing [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1], leftmost 3002, rightmost 3028; L: band cols 3005..3036, differing cells 67 of 352, rows differing [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1], leftmost 3005, rightmost 3036; F: band cols 3008..3062, differing cells 74 of 605, rows differing [1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1], leftmost 3008, rightmost 3062
CHECK4 defect global solution: PASS -- R: cols [2942,3089) violations loops 0, vectorised 0; L: cols [2945,3097) violations loops 0, vectorised 0; F: cols [2948,3123) violations loops 0, vectorised 0
CHECK5a gluing positive: PASS -- R: K=7, k=(0, 1, 3), band gaps (empty cols, incl. wrap) [127, 281, 589], min 127 (>=2m=24; min alignment gap 154-w=127), violations 0; overlapping-margin case: impossible (block width 75 < 154, so boxes of copies 154 apart cannot overlap); L: K=7, k=(0, 1, 3), band gaps (empty cols, incl. wrap) [122, 276, 584], min 122 (>=2m=24; min alignment gap 154-w=122), violations 0; overlapping-margin case: impossible (block width 80 < 154, so boxes of copies 154 apart cannot overlap); F: K=7, k=(0, 1, 3), band gaps (empty cols, incl. wrap) [99, 253, 561], min 99 (>=2m=24; min alignment gap 154-w=99), violations 0; overlapping-margin case: impossible (block width 103 < 154, so boxes of copies 154 apart cannot overlap)
CHECK5b negative controls (fail expected except shifts that are multiples of P d-period): PASS -- R: second copy shifted by sh in 1..153 (K=3): 152 fail, 1 pass [77]; d-period of P 77; time-shifted copy by 1 row: violations 158; bands closer than 2m: cannot be built with 154-aligned copies (min band gap 127); L: second copy shifted by sh in 1..153 (K=3): 152 fail, 1 pass [77]; d-period of P 77; time-shifted copy by 1 row: violations 176; bands closer than 2m: cannot be built with 154-aligned copies (min band gap 122); F: second copy shifted by sh in 1..153 (K=3): 143 fail, 10 pass [14, 28, 42, 56, 70, 84, 98, 112, 126, 140]; d-period of P 14; time-shifted copy by 1 row: violations 150; bands closer than 2m: cannot be built with 154-aligned copies (min band gap 99)
CHECK6 forward persistence: PASS -- R: 2000 rows evolved over 875 columns, mismatches 0; L: 2000 rows evolved over 880 columns, mismatches 0; F: 2000 rows evolved over 903 columns, mismatches 0
CHECK7 Q-defects: PASS -- R: all 44 Q have a witness in every 12-row block: True; Q lacking: []; L: all 44 Q have a witness in every 12-row block: True; Q lacking: []; F: all 44 Q have a witness in every 12-row block: True; Q lacking: []

sha256:
99210f1f067fa044f453d8b8c2cf25c71665eec069df6e0cc860876cde86028a  m11/t293_SH/pat_w2_R.npy
55ae5ae5323b351f78b215b8082ab5450d982f174c42b2a2a1f1ee5d89b7736b  m11/t293_SH/pat_w2_R.a0
a5eed982c9742739e0d7ab10c8828422d3100b655f3082935a256bde7cc4dc97  m11/t294_sat/hits/hit_R_w27_p11_t0_b2.txt
7cf6159fcaa43564d96ee599c185d9eba31ffccdad3cf6749a479ba2fd8269f7  m11/t293_SH/pat_w2_L.npy
55ae5ae5323b351f78b215b8082ab5450d982f174c42b2a2a1f1ee5d89b7736b  m11/t293_SH/pat_w2_L.a0
4e077bf75b4c1dac8e9221cec5844639d920547ff000842751527d66021e9e41  m11/t294_sat/hits/hit_L_w32_p11_t0_b5.txt
03813e36286241c641639109470545844e1d6bb7bae372c78b1e6d414acf0c8b  m11/t293_SH/pat_w2_F.npy
55ae5ae5323b351f78b215b8082ab5450d982f174c42b2a2a1f1ee5d89b7736b  m11/t293_SH/pat_w2_F.a0
af5f6c59d74a6b18e358e7042b92b002ef8e54cbd61107d52ba18ad5e5337d0d  m11/t294_sat/hits/hit_F_w55_p11_t0_b8.txt

CPU time: 9.5 s
ALL PASS
```
