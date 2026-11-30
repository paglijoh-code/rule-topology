# Paper 4: programs and data

Programs, data and certificates behind the paper *Threshold machines, affine rounds and the square-root gap in two-heap push-subtraction tables* by Johnny Paglino. In the paper, paths in typewriter font are relative to this folder (the paper writes bare folder names such as `t81_as/` for `m11/t81_as/`). MIT license (see `../LICENSE`).

## What is here

- `m11/`: the case-study folders the paper cites, each with its Python/C/shell programs: `t81_as`, `t92_bridge`, `t95_asfix`, `t100_nf`, `t103_multi`, `t114_fd`, `t117_cut`, `t21_glue` (with `cert.py`), `t57_converse`, `t263_K_F1`, `t272_affine`, `t273_ref272`, `t274_lemmaW`, `t275_refW`, `t291_nf`, `t292_nfscan`, `t293_SH`, `t294_sat` (with the C solver `cdcl.c`), `t295_answer`, `t296_census`, and `t40_GRk` (`certk.py`, the checker of Theorem G-R_k, with its parameter files `params/*.json`, and `probe_degen.py`). A folder named `tK_...` belongs to the paper's track T*K*.
- Helper modules those programs import from other folders: `m11/t37_product/prod.py`, `m11/t28_corner/corner.py`, `m11/t26_farfield/ff.py`, `m11/t96_fa/fa96.py`.
- `m12/cproof/` and `m12/e1proof/`: the computer parts of the proofs for the chain C1 and the exponential wall E1 (`m12/bfchain.c` is the independent brute force used by E1) and the review programs.
- `m14/t295/`: the fresh-code certificate for T295 (`cert/cert.py`, `cert/CERT.md`), `desk_check/`, and the referee scripts with the witness file.
- Small text inputs the programs read: `m5d/results/census.jsonl`, `m5a/walls_exact.jsonl` and the per-wall `.json` summaries in `m5a/out/` and `m5d/out/s2b/`; `m11/t10_misfits/misfit_table.jsonl`; `m11/t31_GRall/found/*.json` (the 45 wall certificates `bounds273.py` reads); `m11/t260_lemmaR_comp/comp5d.txt`; `m11/t92_bridge/out_bridge92.jsonl`; `m11/t21_glue/cert_params.json`; `m11/t21_glue/strip_all.txt` (the strip certificates, read by `cert.py` and `certk.py` for R5) and the checker outputs `cert_A.txt`, `cert_B.txt` for walls A and B; the three stationary-defect files `m11/t294_sat/hits/hit_{R,L,F}_*.txt`, and `m11/t293_SH/pat_w2_{R,L,F}.npy` (1.8 KB each) and `.a0`, which the T295 certificate loads and hashes (SHA-256 values in `m14/t295/cert/CERT.md`).
- Data the paper cites: `m11/t273_ref272/runs/bounds_Z1_20.txt`, `m11/t275_refW/runs/w2_275.out`.

Not copied, because they already exist in the public repository: the Lean library and `WallLaw` (`../lean/FamilyMain.lean`, `def WallLaw`, with `family_wall_law`), and the certificate format `m6-cert-1` (`../docs/certificate-format.md`; instances for walls A and B in `../lean/Cert/WA`, `../lean/Cert/WB`, and the wall table with each wall's status LEAN / PENDING / COMP, `../certificates/walls.csv`, which the paper cites as `walls.csv`).

The proofs themselves are in the paper. The working notes in which they were first written and refereed (the tracks T*k* the paper names) are not published.

## What is computer-checked and what is not

The paper tags every claim. Of its tags, 39 are proved, 7 proved by hand, 8 proved computer-assisted, 33 computed, 15 argued and 14 open.

- **Hand proofs.** The results of the sections on affine rounds, the threshold machine, its growth types and the general theorem (Theorem W') are proved by hand in the paper and are not machine-checked.
- **Proved, computer-assisted.** The exponential wall E1 (a closed form checked by `m12/e1proof/prove.py` and `typecheck.py`, against an independent brute force `bfchain` and the blind review programs in `review/`) and the first composed wall C1 (`m12/cproof/cert.py`).
- **Lean.** Only `WallLaw` (the statement used by Corollary W2') is Lean-checked, in the main library. The 34 LEAN walls and the three positivity conditions on them (`m11/t275_refW/w2_275.py`, output `runs/w2_275.out`) are not rerun here: the script reads `lean/Cert/*/Round.lean` for all 34 walls, of which the public repository holds two.
- **Computed.** Census tables and window maxima (`t272_affine`, `t273_ref272`), non-vacuity tables (`t275_refW/nv275.py`), the SAT searches for stationary defects (`t294_sat`) and their census (`t296_census`). The T295 certificate (`m14/t295/cert/cert.py`) checks, for the three phases of wall 2, seven items (global solution, margins, band differs, defect solution, gluing, negative controls, persistence, Q-defects) and prints ALL PASS. These are finite computations, not Lean.

## Rerunning

Python 3.9 or later with `numpy`; a C compiler for `cdcl.c`, `m12/cproof/rows.c`, `m12/cproof/rowstep.c`, `m12/bfchain.c`. Run from this folder, with `-I`:

    nice -n 10 python3 -I m11/t272_affine/tab272.py          # census table; output identical to m11/t273_ref272/tab272_rerun.out
    nice -n 10 python3 -I m11/t273_ref272/bounds273.py 1,2,11,12_11 3   # window maxima of one Z1 wall, a few seconds
    nice -n 10 python3 -I m14/t295/cert/cert.py               # prints ALL PASS, about 10 s

Most programs were written to run from the root of the working repository and use paths such as `m11/t21_glue/...`; this folder keeps those names, so run them from here. `cert.py` rewrites `m14/t295/cert/CERT.md` when it runs.

## What was left out

- Large or binary tables: `m12/e1proof/e1.0`, `e1.1`, `e1.2` (17 MB each; regenerate with `bfchain 4200 2 1,3,4,5,6 1,4 2,4,6 e1` after compiling `m12/bfchain.c`; needed by `prove.py` and `typecheck.py`), `m12/cproof/tables/*` (up to 1.3 GB; regenerated by `cert.py` through `rows`), the compiled `rows`, `rowstep.so`, `bfchain`, `m11/t294_sat/cdcl` (compile from the `.c` files; `csim.py` falls back to Python with `CSIM_PY=1`), the `.pre` row arrays under `m5d/out` and `m5a/out` (needed by `verify272.py`, `rounds272.py` and the census programs), `m11/t292_nfscan/series/*.npz`, `m11/t296_census/data/` (42 MB).
- The working notes (proof drafts, referee reports, result summaries), outputs, logs, `desk/` folders, and the other 600+ stationary-defect files in `t294_sat/hits/`. Some program docstrings still name a note (for example `PROOF.md`); the notes are not included.
- `R_w2.npy`, from which the T293 phase scripts produce `pat_w2_*.npy`.
- `m11/t274_lemmaW/gen274.py` needs `m6/gen/fam` (the certificate generator), which is not included; the public `../certgen/` is the corresponding generator.
- `m11/t296_census/*.sh` and `census.py` read the full `hits/` folder and `t292_nfscan` walls; they do not run on this subset.
- The program folders `t37_product`, `t28_corner`, `t26_farfield`, `t96_fa` contain only the module that is imported; their other programs are not included.

## About this export

This folder was copied from the author's working repository on 29 November 2026. The programs are unchanged, except for path edits: four files (`m12/cproof/review/ref/cmp.py`, `m12/cproof/review/ref/conc.py`, `m11/t21_glue/all.sh`, `m11/t274_lemmaW/gen274.py`) had absolute paths of the author's machine, which now are relative to the script or to the system temporary directory. `t40_GRk` and the three `t21_glue` text files were added the same day; `certk.py 1,2,5,6,12_5` (output identical to the stored one) and `probe_degen.py` were rerun from this folder. Three programs were rerun from this folder before that: `tab272.py` (output byte-identical to the stored rerun), `bounds273.py` on one wall (matches `runs/bounds_Z1_20.txt`), and `cert.py` (ALL PASS, `CERT.md` identical).
