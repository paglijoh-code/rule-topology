/-
T243's Theorem E2 (m11/t243_era2/era2_243.py), transcribed query by query.  Hand-written.  Modes G, Z, E, K
(`run_fam`, the zone 0 <= J <= 5N+5, one `rule`/`cons` with a family field) and `right` / `front` (`right()` with its
two parameter sets: same prop, different constraints).  Unknowns (z0..z4) = (M, A, Q, R, T) as in base241 (whose L,
n_, N_, h_, mod2, half, Fval, Gof, top, sparse, added1, copy, psiP are reused); eraA240's oddl is B44's oddl (its N_
and normmod are the same), and eraU240's Wc / psi are reused (pure functions of the forms passed).  Mutations (MUT) are
off in `all` mode and are left out.  lib/psi243/sanity/mutate code is not transcribed.
-/
import F1.Fam.B241
import F1.Fam.EraU240
namespace F1.Fam.Era2243
noncomputable section
open F1.G
open F1.Fam.B44 (comb oddl)
open F1.Fam.B241 (L n_ N_ h_ mod2 half Fval Gof top sparse added1 copy psiP div6 div6L boff)
open F1.Fam.EraU240 (Wc)

/-- Python `b and X` for a plain Bool b (no query when b is false) -/
def andB (b : Bool) (p : Prog Bool) : Prog Bool := if b then p else .ret false

/-- comb with the label taken mod h into [-3, ...): `while o.ge(-4 - m): m += h` (at most 8 steps) -/
def combwN : Nat → Lin → Lin → Prog Bool
  | 0, _, _ => .fail
  | k + 1, m, r => ite' (geP ((L (-4)).sub m)) (combwN k (m.add h_) r) (comb m r)
def combw (m r : Lin) : Prog Bool := combwN 8 m r

/-- psiP241's Psi_P without its track (rows 0..n+1 branch), labels of bar and triangle wrapped mod h -/
def left1 (P i J r : Lin) : Prog Bool :=
  ite' (geq n_ i)
    ((Gof i).bind fun g00 =>
     (copy P i J r g00).bind fun cv =>
     let g0 := cv.2
     let x := (n_.addc (-6)).sub ((i.sub ((n_.addc 1).sub P)).smul 2)
     let b0 := (N_.addc 2).sub P
     (ite' (andP (geq i ((n_.addc 1).sub P)) (andP (geq J b0) (andP (geq ((n_.addc (-3)).sub P) J)
           (geP ((g0.add (J.smul 2)).sub (x.addc 3))))))
       ((mod3 (J.sub b0)).bind fun off => (combw (x.addc (boff off)) r).bind fun v => .ret (some v))
       (.ret cv.1)).bind fun v1 =>
     (ite' (andP (geq J ((n_.addc (-2)).sub P)) (andP (geq (n_.addc (-4)) J) (geq i (J.addc 4))))
       ((combw (((J.sub i).smul 2).add (n_.addc 2)) r).bind fun v => .ret (some v))
       (.ret v1)).bind fun v2 =>
     match v2 with | some b => Prog.ret b | none => top i J r)
    (orP (sparse J r) (added1 P J r))

/-- psi2a: the closed form Psi2_s without the row-0 / row-(n+1) corrections -/
def psi2a (s i J r : Lin) : Prog Bool :=
  let P := (N_.addc (-1)).add s
  let b := ((N_.smul 2).addc 2).sub s
  let T := ((N_.smul 2).addc 1).sub s
  let tau := (L (-3)).sub s
  let t := J.sub i
  (eqq s N_).bind fun sN =>
  ite' (geq t (L (-1)))
    (ite' (ltq i n_)
      (ite' (geq (N_.addc (-2)) t)
        (ite' (ltq i b) (comb (t.smul 2) r) ((oddl (t.addc 2)).bind fun m => comb m r)) <|
       ite' (eqq t (N_.addc (-1))) (comb (L (-2)) r) <|
       ite' (eqq t N_) (comb (L (-3)) r) <|
       ite' (ltq t T) (Fval i J r) <|
       ite' (eqq t T) (Wc ((n_.addc (-2)).sub (s.smul 2)) r) <|
       ite' (geq ((N_.smul 2).addc (-2)) t) (comb ((t.sub N_).smul 2) r) <|
       ite' (eqq t ((N_.smul 2).addc (-1))) (comb (L (-2)) r) <|
       ite' (eqq t (N_.smul 2)) (comb (L (-3)) r) (Fval i J r)) <|
     ite' (andB sN (andP (eqq i n_) (andP (geq t (N_.addc (-1))) (geq ((N_.smul 2).addc (-2)) t))))
       (comb ((t.sub N_).smul 2) r) <|
     ite' (geq ((if sN then N_.smul 2 else N_).addc (-2)) t) ((oddl (t.addc 2)).bind fun m => comb m r)
       (Fval i J r)) <|
  ite' (andB sN (andP (geq i (L 5)) (andP (geq t ((L (-2)).sub N_)) (geq (L (-2)) t))))
    ((oddl (t.addc 2)).bind fun m => comb m r) <|
  ite' (eqq t (L (-2))) (comb (L (-1)) r) <|
  ite' (andP (geq i (N_.addc 2)) (eqq t tau))
    (if sN then comb (L (-3)) r else Wc ((n_.addc (-4)).sub (s.smul 2)) r) <|
  ite' (andP (eqq t (L (-3))) (geq i (L 5))) (comb (L (-3)) r) <|
  ite' (andP (eqq t (L (-4))) (geq i (L 5))) (comb (L (-2)) r) <|
  ite' (andP (geq (L (-5)) t) (andP (ltq tau t) (geq J ((n_.addc (-4)).sub P))))
    (comb (((t.add N_).addc 3).smul 2) r) <|
  left1 P i J r

/-- Psi2_s(i, J, r): row a = (N-1+s) h + i, 0 <= s <= N -/
def psi2 (s i J r : Lin) : Prog Bool :=
  let P := (N_.addc (-1)).add s
  ite' (eqq s (L 0))
    (ite' (andP (eqq i (n_.addc 1)) (geq (J.sub i) (L (-1)))) (psi2a s i J r) (psiP P i J r)) <|
  (psi2a s i J r).bind fun v0 =>
  (ite' (eqq i (L 0))
    (let x := n_.sub r
     (mod2 x).bind fun m => if m ≠ 0 then .ret v0 else
     (half x).bind fun k =>
     ite' (andP (geq k (L 1)) (andP (geq k (s.addc (-1))) (andP (mod3eq ((J.add k).addc (-2)) 0)
           (andP (geq (N_.addc 1) (J.add k)) (orP (geq k (L 2)) (geq (N_.addc (-4)) J))))))
       (.ret false) (.ret v0))
    (.ret v0)).bind fun v =>
  ite' (andP (eqq i (n_.addc 1)) (geq (N_.addc (-2)) J))
    (let c3 := (n_.addc (-3)).sub P
     (geq J c3).bind fun bm =>
     let m := if bm then J else c3
     let st := (m.smul 2).addc 6
     ite' (orP (geq (st.addc (-4)) r)
             (andP (eqq r (st.addc (-2))) (andP (ltq J c3) (mod3eq (J.add P) 0))))
       (if v then geq r (L 1) else .ret false)
       (andP (geq r st) (mod3eq (r.add J) 0)))
    (.ret v)

/-- form: s = -1 is base241's Psi_{N-2}, s = N+1 is eraU240's psi with b = N+1, else psi2 -/
def form (s i J r : Lin) : Prog Bool :=
  ite' (eqq s (L (-1))) (psiP (N_.addc (-2)) i J r) <|
  ite' (eqq s (N_.addc 1)) (F1.Fam.EraU240.psi i J r (N_.addc 1)) (psi2 s i J r)

/-- cellval: i < 0 reads the period below (s - 1, i + h); r reduced mod n into [0, n), r2 = 0 gives False -/
def cellval (s i J r : Lin) : Prog Bool :=
  (ite' (ltq i (L 0)) (.ret (s.addc (-1), i.add h_)) (.ret (s, i))).bind fun si =>
  (normmod r n_).bind fun p =>
  ite' (eqq p.1 (L 0)) (.ret false) (form si.1 si.2 (J.addc (-p.2)) p.1)

def S1 : List Lin := [L 1, L 2, n_, n_.addc 1]

/-- one iteration of rule's loop over k: both cellval tests always run; live accumulates -/
def stepK (s i J r : Lin) (live : Bool) (k : Lin) : Prog Bool :=
  (ite' (andP (eqq J (L 0)) (ltq r k)) (cellval s ((i.add r).sub k) (L 0) (k.sub r))
     (cellval s i J (r.sub k))).bind fun b1 =>
  (cellval s (i.sub k) J (r.add k)).bind fun b2 => .ret (live || b1 || b2)

/-- era2_243's `rule(s, i, J, r)` (its `prop`) -/
def ruleS (s i J r : Lin) : Prog Bool :=
  (form s i J r).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) k => acc.bind fun live => stepK s i J r live k) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (notP (.ret live))).bind fun want => .ret (me == want)

inductive Fm where
  | G | Z | E | K

structure Case where
  fam : Fm
  al : Int
  be : Int
  rho : Int
  sg : Int

def ii (c : Case) : Lin := L c.al (A := 6)
def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 6)
/-- G: s = 3T + sigma; Z, E, K: s = 0, N, N + 1 (FAM) -/
def ss (c : Case) : Lin :=
  match c.fam with
  | .G => L c.sg (T := 3)
  | .Z => L 0
  | .E => N_
  | .K => N_.addc 1

def rule (c : Case) : Prog Bool := ruleS (ss c) (ii c) (JJ c) (rr c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), ii c, (n_.addc 1).sub (ii c), JJ c, ((N_.smul 5).addc 5).sub (JJ c), rr c, (n_.addc (-1)).sub (rr c)] ++
  (match c.fam with
   | .G => [(ss c).addc (-1), (N_.addc (-1)).sub (ss c)]
   | _ => [L 0 (T := 1), L 0 (T := -1)])

/-- cases(fam): alpha in range(6), beta in range(3), rho in range(6), sigma in range(3) for G (else [0]) -/
def cases (fam : Fm) : List Case :=
  [0, 1, 2, 3, 4, 5].flatMap fun al => [0, 1, 2].flatMap fun be => [0, 1, 2, 3, 4, 5].flatMap fun rho =>
  ((match fam with | .G => [0, 1, 2] | _ => [0]) : List Int).map fun sg => ⟨fam, al, be, rho, sg⟩

def allCasesG : List Case := cases .G
def allCasesZ : List Case := cases .Z
def allCasesE : List Case := cases .E
def allCasesK : List Case := cases .K

/-- right() / front: a case (alpha, beta, rho, sigma), s = 3T + sigma -/
structure RCase where
  al : Int
  be : Int
  rho : Int
  sg : Int

def iiR (c : RCase) : Lin := L c.al (A := 6)
def JJR (c : RCase) : Lin := L c.be (Q := 3)
def rrR (c : RCase) : Lin := L c.rho (R := 6)
def ssR (c : RCase) : Lin := L c.sg (T := 3)

/-- right()'s prop: form(s, i, J, r) == Fval(i, J, r) -/
def ruleRt (c : RCase) : Prog Bool :=
  (form (ssR c) (iiR c) (JJR c) (rrR c)).bind fun a =>
  (Fval (iiR c) (JJR c) (rrR c)).bind fun b => .ret (a == b)

/-- right()'s constraints for (lo, hi0, hi1, slo, shi, cc) -/
def consRG (lo hi0 hi1 slo shi cc : Int) (c : RCase) : List Lin :=
  [L (-1) (M := 1), iiR c, (n_.addc 1).sub (iiR c), (JJR c).sub (((N_.smul lo).addc cc)),
   ((N_.smul hi0).addc hi1).sub (JJR c), rrR c, (n_.addc (-1)).sub (rrR c), (ssR c).addc (-slo),
   (N_.addc shi).sub (ssR c)]

/-- mode `right`: right() defaults (4, (5, 6), -1, 1, c = 3) -/
def consRt (c : RCase) : List Lin := consRG 4 5 6 (-1) 1 3 c
/-- mode `front`: right(4, (4, 2), 0, 0, ..., 1) -/
def consFr (c : RCase) : List Lin := consRG 4 4 2 0 0 1 c

/-- right()'s loop: alpha in range(6), beta in range(3), rho in range(6), sigma in range(3) -/
def allCasesRt : List RCase :=
  [0, 1, 2, 3, 4, 5].flatMap fun al => [0, 1, 2].flatMap fun be => [0, 1, 2, 3, 4, 5].flatMap fun rho =>
  [0, 1, 2].map fun sg => ⟨al, be, rho, sg⟩

def ruleFr (c : RCase) : Prog Bool := ruleRt c
def allCasesFr : List RCase := allCasesRt

end
end F1.Fam.Era2243
