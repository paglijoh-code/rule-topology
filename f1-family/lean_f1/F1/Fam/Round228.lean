/-
T228's round field (m11/t228_round/round228.py), transcribed query by query.  Hand-written.
Python has no mode literally named `all`; the proof modes are `band` (THEOREM B, 27 cases), `line` (THEOREM L, 9 cases) and
`slack` (LEMMA S, 27 cases), each `run(kind)` over its case list.  Correspondence with the Python printout lines
"THEOREM BAND ...", "THEOREM LINE ...", "THEOREM SLACK ...":
  ruleBand / consBand / allCasesBand   (band_prop / band_cons)
  ruleLine / consLine / allCasesLine   (line_prop / line_cons)
  ruleSlack / consSlack / allCasesSlack (slack_prop / slack_cons)
Unknowns z0..z5 = (M, R, I, V, q, Lam), 7-tuples (c, M, R, I, V, q, Lam).  K1 = 5 (the `--k1` default).  Mutations (MUT) are off
and left out.  The module globals LAM, n_, N_, h_, SS (rebound by T245) are explicit arguments: `Fr` (n, N, h; SS derived) from
F1.Fam.Lat223, and `LAM : Lin` for gam, phik, psi and the rules.  lib228 is not used by these modes (only by `concrete`/`grid`).
-/
import F1.Fam.Lat223
namespace F1.Fam.Round228
noncomputable section
open F1.G
open F1.Fam.Lat223 (Fr Kind comb cellval)

/-- round228's L(c, M, R, I, V, q, Lam) -/
def L (c : Int) (M R I V q Lam : Int := 0) : Lin := ⟨c, M, R, I, V, q, Lam⟩

/-- round228's n_, N_, h_ -/
def n_ : Lin := L 5 6
def N_ : Lin := L 2 3
def h_ : Lin := L 7 6
/-- the frame of round228 -/
def fr : Fr := ⟨n_, N_, h_⟩
/-- round228's default LAM = L(Lam=1) -/
def LAM0 : Lin := L 0 (Lam := 1)
/-- K1[0], default 5 -/
def K1 : Int := 5

/-- v = h q + s >= h N - 1  <=>  q >= N, or q = N - 1 and s = h - 1 -/
def line_test (F : Fr) (q s : Lin) : Prog Bool :=
  orP (geq q (F.N.addc 0)) (andP (eqq q (F.N.addc (0 - 1))) (eqq s (F.h.addc (-1))))

/-- v + j >= h N - 1 - 2[i >= n], with s + j normalised mod h -/
def row_test (F : Fr) (q s j i : Lin) : Prog Bool :=
  (ite' (geq i F.n) (.ret (Lin.const (-2))) (.ret (Lin.const 0))).bind fun e =>
  (normmod ((s.add j).sub e) F.h).bind fun wk =>
  let q2 := q.sub (Lin.const wk.2)
  orP (geq q2 F.N) (andP (eqq q2 (F.N.addc (-1))) (eqq wk.1 (F.h.addc (-1))))

/-- Phi_k's value at the round-k coordinates of the block (q, s, J) -/
def phik (F : Fr) (LAM q s J r : Lin) : Prog Bool :=
  (normmod (s.add F.N) F.h).bind fun sc =>
  let q2 := (q.sub LAM).sub ((F.N.smul 3).addc (-1 + 0))
  let q2 := q2.sub (Lin.const sc.2)
  cellval F q2 sc.1 J r

/-- the field F's value at relative row i, seam coordinate j, residue r -/
def Ffield (F : Fr) (i j r : Lin) : Prog Bool :=
  ite' (geP ((F.n.sub i).sub (Lin.const 1)))
    ((normmod (j.addc 0) F.N).bind fun p => comb ((p.1.smul 2).addc (-1)) r)
    ((normmod (j.addc 2) F.N).bind fun p => comb ((p.1.smul 2).addc (-2)) r)

/-- Gamma_k at block (q, s, J, i, j) (j = J - Lam - i), residue r -/
def gam (F : Fr) (LAM q s J i j r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    ((geq i F.n).bind fun big_i =>
     let t := if big_i then Lin.const (-2) else Lin.const 0
     ite' (orP (line_test F q s) (row_test F q s j i))
       (let cutoff := t.add F.N
        ite' (geP ((cutoff.sub j).sub (Lin.const 1))) (phik F LAM q s J r) (Ffield F i j r))
       (let cs := if big_i then Lin.const (-2) else F.N
        ite' (geP ((cs.sub j).sub (Lin.const 1))) (cellval F q s J r) (Ffield F i j r)))
    (.ret false)

/-- Psi = Phi_k on the line v >= hN-1, Phi_{k-1} below -/
def psi (F : Fr) (LAM q s J r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    (ite' (line_test F q s) (phik F LAM q s J r) (cellval F q s J r))
    (.ret false)

/-- one read of the band rule: a block (q, s, J, i, j, r) -/
structure Blk where
  q : Lin
  s : Lin
  J : Lin
  i : Lin
  j : Lin
  r : Lin

/-- the loop body of reads_band for one e, then the rest of SS -/
def readsE (F : Fr) (q s J i j r : Lin) : List Lin → Prog (List Blk)
  | [] => .ret []
  | e :: es =>
    (normmod (r.sub e) F.n).bind fun rk =>
    (normmod (s.add (Lin.const rk.2)) F.h).bind fun sk =>
    let b1 : Blk := ⟨q.sub (Lin.const sk.2), sk.1, J.sub (Lin.const rk.2), i, j.sub (Lin.const rk.2), rk.1⟩
    (normmod (i.sub e) F.h).bind fun ik =>
    (normmod (r.add e) F.n).bind fun rk2 =>
    (normmod ((s.sub e).add (Lin.const rk2.2)) F.h).bind fun sk2 =>
    let j2 := (j.sub (Lin.const rk2.2)).add (e.sub (F.h.smul ik.2))
    let b2 : Blk := ⟨q.sub (Lin.const sk2.2), sk2.1, J.sub (Lin.const rk2.2), ik.1, j2, rk2.1⟩
    (readsE F q s J i j r es).bind fun rest => .ret (b1 :: b2 :: rest)

/-- reads_band(o, q, s, J, i, j, r) -/
def reads_band (F : Fr) (q s J i j r : Lin) : Prog (List Blk) := readsE F q s J i j r F.SS

/-- `any(gam(o, *blk))` with early return, as in rule_band's loop -/
def anyGam (F : Fr) (LAM : Lin) : List Blk → Prog Bool
  | [] => .ret false
  | b :: bs => ite' (gam F LAM b.q b.s b.J b.i b.j b.r) (.ret true) (anyGam F LAM bs)

def rule_band (F : Fr) (LAM q s J i j r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    ((reads_band F q s J i j r).bind fun bs => (anyGam F LAM bs).bind fun b => .ret (!b))
    (.ret false)

/-- read_line: None (here `none`) if J' < 0, else Psi's value at the read -/
def read_line (F : Fr) (LAM q s J r da dd : Lin) : Prog (Option Bool) :=
  (normmod (r.add dd) F.n).bind fun rk =>
  let J2 := J.add (Lin.const (-rk.2))
  ite' (geP J2)
    ((normmod (s.add (da.add (Lin.const rk.2))) F.h).bind fun sk =>
     (psi F LAM (q.sub (Lin.const sk.2)) sk.1 J2 rk.1).bind fun v => .ret (some v))
    (.ret none)

/-- Python truthiness of a bool-or-None -/
def truthy : Option Bool → Bool
  | some true => true
  | _ => false

/-- rule_line's loop over e in SS -/
def ruleLineE (F : Fr) (LAM q s J r : Lin) : List Lin → Prog Bool
  | [] => .ret true
  | e :: es =>
    (read_line F LAM q s J r (Lin.const 0) (e.smul (-1))).bind fun v0 =>
    (match v0 with
     | none => read_line F LAM q s J r (r.sub e) ((e.sub r).sub r)
     | some b => .ret (some b)).bind fun v =>
    if truthy v then .ret false else
    (read_line F LAM q s J r (e.smul (-1)) e).bind fun w =>
    if truthy w then .ret false else ruleLineE F LAM q s J r es

def rule_line (F : Fr) (LAM q s J r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1))) (ruleLineE F LAM q s J r F.SS) (.ret false)

-- ---------- theorems

def band_forms (rho iota theta : Int) : Lin × Lin × Lin × Lin :=
  (L rho (R := 3), L iota (I := 3), L theta (V := 3), L 0 (q := 1))

/-- band_prop(rho, iota, theta) -/
def ruleBand (c : Int × Int × Int) : Prog Bool :=
  let (r, i, j, q) := band_forms c.1 c.2.1 c.2.2
  let J := (LAM0.add i).add j
  (normmod ((Lin.const (-3)).sub j) h_).bind fun sw =>
  (gam fr LAM0 q sw.1 J i j r).bind fun a =>
  (rule_band fr LAM0 q sw.1 J i j r).bind fun b => .ret (a == b)

def common_cons : List Lin :=
  [L (-1) (M := 1), LAM0.sub ((N_.smul (K1 - 1)).addc 1), (L 0 (q := 1)).addc 1,
   (LAM0.add ((N_.smul 3).addc (-1))).sub (L 0 (q := 1))]

/-- band_cons(rho, iota, theta) -/
def consBand (c : Int × Int × Int) : List Lin :=
  let (r, i, j, _) := band_forms c.1 c.2.1 c.2.2
  common_cons ++ [r, (n_.addc (-1)).sub r, i, (h_.addc (-1)).sub i, j.add (n_.addc 6), ((n_.smul 2).addc 5).sub j]

/-- run("band"): cases = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)] -/
def allCasesBand : List (Int × Int × Int) :=
  ([0, 1, 2] : List Int).flatMap fun a => ([0, 1, 2] : List Int).flatMap fun b =>
    ([0, 1, 2] : List Int).map fun c => (a, b, c)

/-- line_prop(rho, theta) -/
def ruleLine (c : Int × Int) : Prog Bool :=
  let r := L c.1 (R := 3)
  let s := L c.2 (I := 3)
  let J := L 0 (V := 1)
  let q := L 0 (q := 1)
  (psi fr LAM0 q s J r).bind fun a => (rule_line fr LAM0 q s J r).bind fun b => .ret (a == b)

/-- line_cons(rho, theta) -/
def consLine (c : Int × Int) : List Lin :=
  let r := L c.1 (R := 3)
  let s := L c.2 (I := 3)
  let J := L 0 (V := 1)
  common_cons ++ [r, (n_.addc (-1)).sub r, s, (h_.addc (-1)).sub s, J, (LAM0.addc (-6)).sub J]

/-- run("line"): cases = [(a, b) for a in range(3) for b in range(3)] -/
def allCasesLine : List (Int × Int) :=
  ([0, 1, 2] : List Int).flatMap fun a => ([0, 1, 2] : List Int).map fun b => (a, b)

/-- slack_prop(rho, iota, theta) -/
def ruleSlack (c : Int × Int × Int) : Prog Bool :=
  let (r, i, j, q) := band_forms c.1 c.2.1 c.2.2
  (normmod ((Lin.const (-3)).sub j) h_).bind fun sw =>
  let J := (LAM0.add i).add j
  (cellval fr q sw.1 J r).bind fun a => (Fam.Round228.Ffield fr i j r).bind fun b => .ret (a == b)

/-- slack_cons(rho, iota, theta) -/
def consSlack (c : Int × Int × Int) : List Lin :=
  let (r, i, j, _) := band_forms c.1 c.2.1 c.2.2
  [L (-1) (M := 1), LAM0.sub ((N_.smul K1).addc 1), r, (n_.addc (-1)).sub r, i, (n_.addc (-1)).sub i, j,
   (N_.addc (-1 + 0)).sub j, (L 0 (q := 1)).addc 2, (L 0 (q := 1)).smul (-1)]

/-- run("slack"): same 27 cases as band -/
def allCasesSlack : List (Int × Int × Int) := allCasesBand

end
end F1.Fam.Round228
