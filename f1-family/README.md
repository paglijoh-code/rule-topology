# The F1 family: Lean 4 checks and the programs behind them

Lean files and Python programs for the paper *A one-parameter family of square-root outcome walls: ({1,2,n,n+1}, n) for every n ≡ 5 (mod 6)* by Johnny Paglino. In the paper, paths in typewriter font are relative to this folder. MIT license (see `../LICENSE`).

## What is here

- `lean_f1/`: the Lean 4 library (toolchain in `lean_f1/lean-toolchain`, no dependencies).
- `t44_F1table/`, `t223_lattice/`, `t228_round/`, `t235_corner/`, `t238_band1/`, `t239_band/`, `t240_shift/`, `t241_period/`, `t242_end/`, `t243_era2/`, `t245_yeq/`: the Python case-search programs (`lp44.py` and the family programs that call it) that the Lean theorems check, with the helper modules they import. Only the `.py` files are included: notes, logs and outputs of the working repository are not.
- `t226_seam/`, `t230_base/`, `t231_ref228/`, `t244_referee/`: the programs of the rounds beyond the band. `seam226.py` is Theorem G (T226; `prove`, `full 8`, `concrete`, `geo`) with `gfield226.py`; `base230.py`, `round230.py`, `box230.py`, `diag230.py`, `truetab230.py` are the base of the round induction (T230: Lemma D, the box, Theorem B and Lemma S at fixed rounds); `farkas231.py`, `reads231.py`, `table231.py` are the referee reading of T228's reduction (T231); `rightP244.py` is the right-of-zone step of T241 (T244).
- `t261_g4_top/`, `t269_g4_R2/`: the G4 track (the family ({2,3,4,n,n+2}, n)): `top.py`, `chk.py` compute the top row a* for given n; `gen.py`, `rounds.py`, `fit.py`, `tables.py` compute row preperiods of G4 and their round structure (T269). They write and read `.npy` files in their own folder, which are not included.
- `t268_W/`, `t270_ref268/`: Theorem W, Lemma P and the preperiod table of Link 7 (`w268.py`, `pre268.py`, T268) and the referee checks of them (`ref270.py`, `audit270.py`, T270).
- `t271_g4_proof/`, `t277_guess/`: the uniform proof that the G4 closed form solves the bulk rule (`bulk271.py` with `lp271.py`, `conc.py` and the helpers of T271) and the machine search for closed forms (T277, which adds no result).
- `t32_F1wall/`, `t26_farfield/`, `t257_fable_g4/`, `t39_F1uniform/`, `t217_tiles/`, `t21_glue/`: only the modules the programs above import (`Fform.py`, `ff.py`, `g4tab.py`, `cert39.py`, `lib217.py`, `tiles217.py`, `zgen.py`) and `cert_n11.txt` to `cert_n53.txt`, the small text files that `lib228.py` reads at run time.

## What is checked in Lean, and what is not

Each Python family program runs an exact linear-arithmetic case search (`lp44`) and prints ALL OK when every case passes. Each Lean family file `lean_f1/F1/Fam/X.lean` is a hand transcription of that program's `prop` (same queries, same order). The generator `lean_f1/gen/genr.py` runs the Python program against a recording oracle and writes the case split and a Farkas certificate per leaf to `lean_f1/F1/Gen3/X/`. The top theorem of each family is

    F1.Gen3.X.all : ∀ c ∈ allCases, Holds (rule c) (cons c)

that is, for every case of the Python mode's case list and every integer point of that case's constraints, the program returns true. The generator is not trusted: a wrong certificate only makes the kernel check fail.

Built, with axioms `propext`, `Classical.choice`, `Quot.sound` only (`lean_f1/chk/axioms3.txt`):

- 21 family theorems, listed with their Python file, mode, cases and leaves in `lean_f1/COVERAGE.md` (2421 cases, 276,039 leaves);
- `F1.zone_cell`, the zone part of Theorem P for all n = 6ν+5, ν ≥ 1 (`lean_f1/F1/ZoneCell.lean`, with `F1/Reflect` and the generated `F1/Gen2`);
- `F1.unique`, the uniqueness induction (`lean_f1/F1/Unique.lean`; axioms `propext`, `Quot.sound`).

**Not in Lean** (as listed in the paper's section on Lean): mode G of `t243_era2/era2_243.py`; `rightP244.py`; the programs of T223, T226 and T230; `round228.py` at round indices K1 = 4 and K1 = 2, which the chain uses (the theorems above are for K1 = 5); Theorem X, Theorem W and Lemma P of Link 7, Lemma R″ and the true table; the hand steps. So no link of the chain past Theorem P is Lean-checked as a whole. The Python programs themselves are not verified; only their verdicts on the families above are re-checked by the kernel.

## Rebuilding

Needs Python 3.9 or later with `numpy`, and [elan](https://github.com/leanprover/elan) for Lean.

The generated files of `F1/Gen` and `F1/Gen2` are included. Those of `F1/Gen3` (about 1 GB) are not; regenerate them family by family (names in `genr.py`'s `FAMS`), from this folder:

    python3 lean_f1/gen/genr.py B44 all        # one family; add -j N for N processes
    lean_f1/build.sh                           # all libraries; about 17.5 h of CPU in the author's build
    lean_f1/chk.sh B44 Top235 Base235          # #print axioms and a forbidden-token grep per family

`build.sh` with arguments builds only the named Lake targets (`F1Core`, `F1Top`, `F1G`, `F1Fam`, `F1Gen3`, ...; see `lean_f1/lakefile.lean`).

## About this export

This folder was copied from the author's working repository on 29 November 2026. The Lean files are unchanged. The Python files are unchanged except for path edits: where a program used a path relative to the author's repository (`m11/...`), it now uses a path relative to the script (`t223_lattice/phi223.py`, `t228_round/lib228.py`, `t217_tiles/lib217.py`, `t217_tiles/tiles217.py`, `t261_g4_top/top.py`, `t261_g4_top/chk.py`, `t269_g4_R2/gen.py`, `rounds.py`, `fit.py`, `tables.py`). Usage lines in docstrings, the `__main__` part of `t39_F1uniform/cert39.py` (which needs files not included) and the example scripts of `t44_F1table/` and `t223_lattice/` still name `m11/` paths and are not meant to be run from here. The two build scripts were rewritten without the author's machine-specific lock and memory guard. For each of the 21 built families, one case was regenerated from this folder and its declarations compared with the files of the author's build: all identical. (`E2G` in `genr.py` is mode G, not built.) From this folder, the programs added on 29 November 2026 were rerun in short modes and their output compared with the stored outputs of the working repository: `seam226.py` (`prove`, `full 8`, `concrete 17`, `geo 11`), `round230.py slack`, `box230.py` (`glue`, `box`), `base230.py` (`cross`, `window`), `diag230.py`, `farkas231.py slack`, `table231.py`, `reads231.py`, `rightP244.py`, `top.py 15`, `w268.py` (`all`, `sanity`, `period`), `pre268.py table`, `ref270.py`, `audit270.py`, `gen.py` and `rounds.py` for G4 at n = 9 (A = 4000 and 200000: the `.npy` files are byte-identical), `bulk271.py` (`all`, `sanity 21`), `g4astar277.py`, `f1corner277.py fit`: the results agree. Not rerun: `tables.py` (needs the `.npy` files of n = 15, 21), `dump271.py`, `rows271.py`, `lper271.py`, `trans271.py` (read `.npy` files of a run folder), `compile277.py`, `misses277.py`, and the longer modes (`mutate`, larger n). The complete Lean build has not been run on this export.
