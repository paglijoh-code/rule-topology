# COVERAGE — which Lean theorem checks which Python `lp44` run

## What every family theorem says
Each family X has a hand transcription `F1/Fam/X.lean` of the Python `prop` (same `o.ge` queries, same forms, same order)
and generated files `F1/Gen3/X/*.lean`.  Its top theorem is

    F1.Gen3.X.all : ∀ c ∈ allCases, Holds (rule c) (cons c)

with `Holds p H := ∀ v : Env, Sat H v → run v p = some true`.  So for every case of the Python mode's case loop (`allCases`
is checked equal to the explicit list by `rfl`) and every integer point v of that case's `base_case` constraints, the
program runs at v without an assertion failure and returns True.  That is exactly the claim `lp44.prove(prop, cons) == "OK"`
makes for every case, i.e. what the Python mode prints as ALL OK.

One generic soundness theorem, `F1.G.sym_sound` (F1/G/Prog.lean), replaces the per-family `ok_*` lemmas of the earlier
`F1/Reflect` build: it says the certificate-driven evaluator `sym` agrees with the concrete run `run v` at every point v
satisfying the hypotheses.  `checkTree_sound`, `split_sound` and `holds_of_tight` lift it to split trees and tightened
constraint lists; the per-case kernel checks are `decide +kernel` on `checkTree`.  No family has its own soundness proof.

Yeq245's Python `assert s == (s0 if k == 1 else s1)` is transcribed as a coefficient-wise check that `.fail`s on mismatch.

Families whose Python has several proof modes carry one theorem per mode.  The Lean family file then has one `rule`/`cons`/
case-list triple per mode, and the generated namespace names the mode (table below).

## Table

| Python file, mode | Lean family file | Top theorem (rule, cons, cases) | cases | leaves | status |
|---|---|---|---|---|---|
| t44_F1table/bulk44.py `all` | F1/Fam/B44.lean | F1.Gen3.B44.all | 27 | 383 | built |
| t235_corner/top235.py `all` | F1/Fam/Top235.lean | F1.Gen3.Top235.all | 18 | 258 | built |
| t235_corner/base235.py `all` (Theorem P) | F1/Fam/Base235.lean | F1.Gen3.Base235.all | 72 | 3339 | built |
| t238_band1/base238.py `all` (Ψ2) | F1/Fam/B238.lean | F1.Gen3.B238.all | 45 | 6036 | built |
| t239_band/base239.py `all` | F1/Fam/B239.lean | F1.Gen3.B239.all | 45 | 9890 | built |
| t240_shift/eraA240.py `all` | F1/Fam/EraA240.lean | F1.Gen3.EraA240.all | 45 | 4574 | built |
| t240_shift/eraU240.py `all` | F1/Fam/EraU240.lean | F1.Gen3.EraU240.all | 135 | 39181 | built |
| t240_shift/eraU240.py `right` | F1/Fam/EraU240.lean | F1.Gen3.EraU240R.all (rule, consR, allCasesR) | 135 | 8753 | built |
| t241_period/base241.py `all` | F1/Fam/B241.lean | F1.Gen3.B241.all | 324 | 76740 | built |
| t228_round/round228.py `band` (Theorem B) | F1/Fam/Round228.lean (+ Lat223.lean) | F1.Gen3.R228B.all (ruleBand, consBand, allCasesBand) | 27 | 23900 | built |
| t228_round/round228.py `line` (Theorem L) | F1/Fam/Round228.lean | F1.Gen3.R228L.all (ruleLine, consLine, allCasesLine) | 9 | 2425 | built |
| t228_round/round228.py `slack` (Lemma S) | F1/Fam/Round228.lean | F1.Gen3.R228S.all (ruleSlack, consSlack, allCasesSlack) | 27 | 54 | built |
| t242_end/end242.py `all` (zone) | F1/Fam/End242.lean | F1.Gen3.End242Z.all | 135 | 22975 | built |
| t242_end/end242.py `right` | F1/Fam/End242.lean | F1.Gen3.End242R.all (rule, consR, allCasesR) | 135 | 5837 | built |
| t242_end/end242.py `compare` | F1/Fam/End242.lean | F1.Gen3.End242C.all (ruleC, consC, allCasesC) | 135 | 10657 | built |
| t245_yeq/yeq245.py `all` | F1/Fam/Yeq245.lean (+ End242, Round228) | F1.Gen3.Yeq245.all | 135 | 14287 | built |
| t243_era2/era2_243.py `K` | F1/Fam/Era2243.lean | F1.Gen3.E2K.all (rule, cons, allCasesK) | 108 | 10737 | built |
| t243_era2/era2_243.py `E` | F1/Fam/Era2243.lean | F1.Gen3.E2E.all (rule, cons, allCasesE) | 108 | 13217 | built |
| t243_era2/era2_243.py `Z` | F1/Fam/Era2243.lean | F1.Gen3.E2Z.all (rule, cons, allCasesZ) | 108 | 14462 | built |
| t243_era2/era2_243.py `right` | F1/Fam/Era2243.lean | F1.Gen3.E2Rt.all (ruleRt, consRt, allCasesRt) | 324 | 6610 | built |
| t243_era2/era2_243.py `front` | F1/Fam/Era2243.lean | F1.Gen3.E2Fr.all (ruleFr, consFr, allCasesFr) | 324 | 1724 | built |
| t243_era2/era2_243.py `G` | F1/Fam/Era2243.lean (rule, cons, allCasesG written) | | 108 | ~172000 (est.) | not generated: see Not covered |

T235's zone part is also proved separately, against F1/Defs.lean's Psi, by the earlier F1/ZoneCell.lean build (F1/Reflect,
F1/Gen2), which this run leaves as built.

round228.py has no mode named `all`; its proof modes are band, line and slack, and each is covered as above.  Its `concrete`
and `grid` modes compare against numpy builds (lib228) and are not lp44 proofs, so they have no Lean counterpart.

## Axioms and forbidden tokens
Recorded per family by `chk3.sh` in `chk/axioms3.txt`: `#print axioms F1.Gen3.X.all`, and a grep of F1/Fam/X.lean and
F1/Gen3/X/ for sorry, native_decide, implemented_by, extern, axiom.

Result of this run (2026-11-29): every built family's top theorem depends on axioms [propext, Classical.choice, Quot.sound]
only, and a grep of F1/G, F1/Fam and F1/Gen3 finds no sorry, native_decide, implemented_by, extern or axiom.

## Not covered
- **era2_243.py `G`** (108 cases, about 172000 leaves estimated from a sample). Not generated or built: at the measured
  0.2-0.5 s of kernel time per leaf this is 10-24 hours of single-build kernel time, more than the night allowed.
  F1/Fam/Era2243.lean already carries its rule, cons and allCasesG (the same file the K, E, Z, right and front theorems use and
  build), so covering it only needs `gen/genr.py E2G all` and the build; nothing new has to be transcribed.
- round228.py `concrete` / `grid` and every family's `sanity`, `mutate`, `cross`, `coords` modes: not lp44 proofs (numpy or
  concrete-n checks), so out of scope, as noted above.
