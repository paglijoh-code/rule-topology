/-
T240's Theorem A (m11/t240_shift/eraA240.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (z0..z4) = (M, A, Q, R, B); n = 6M + 5, N = 3M + 2, h = 6M + 7 (same forms as bulk44's, so n_ N_ h_, `comb`
and `oddl` are reused from B44: eraA240's comb/oddl/normmod are query for query bulk44's, with gap 4; its eq/lt/ge are
the lp44 ones, i.e. eqq/ltq/geq).  Mutations (MUT) are off in `all` mode and are left out.  lib240/psiA240/numpy appear
only in `sanity`, so are not transcribed.
-/
import F1.Fam.B44
namespace F1.Fam.EraA240
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb oddl)

/-- eraA240's L(c, M, A, Q, R, B) -/
def L (c : Int) (M A Q R B : Int := 0) : Lin := ⟨c, M, A, Q, R, B, 0⟩

/-- Fval: the period-N form F at row i, block J, residue r -/
def Fval (i J r : Lin) : Prog Bool :=
  ite' (ltq i n_)
    ((normmod ((J.sub i).sub (L 1)) N_).bind fun p => comb ((p.1.smul 2).addc (-1)) r) <|
  ite' (eqq i n_)
    ((normmod J N_).bind fun p => comb ((p.1.smul 2).addc (-2)) r)
    ((normmod (J.addc (-1)) N_).bind fun p => comb ((p.1.smul 2).addc (-2)) r)

/-- Psi^A at relative row i (i < 0: the period above, bar b+1), block J, residue r -/
def psiB (i J r b : Lin) : Prog Bool :=
  let t := J.sub i
  ite' (geq (L (-2)) t)
    (ite' (geq ((L (-5)).sub N_) t) (comb (((h_.add t)).smul 2) r) <|
     ite' (eqq t ((L (-4)).sub N_)) (comb (L (-2)) r) <|
     ite' (eqq t ((L (-3)).sub N_)) (comb (L (-3)) r) <|
     (oddl (t.addc 2)).bind fun m => comb m r) <|
  ite' (eqq i n_)
    (ite' (geq (N_.addc (-2)) t) ((oddl (t.addc 2)).bind fun m => comb m r) (Fval i J r)) <|
  ite' (eqq i (n_.addc 1))
    (ite' (geq ((N_.smul 2).addc (-2)) t) ((oddl (t.addc 2)).bind fun m => comb m r) (Fval i J r)) <|
  ite' (geq (N_.addc (-2)) t)
    (ite' (geq i b) ((oddl (t.addc 2)).bind fun m => comb m r) <|
     ite' (eqq t (L (-1))) (comb (L (-2)) r) (comb (t.smul 2) r)) <|
  ite' (eqq t (N_.addc (-1))) (comb (L (-2)) r) <|
  ite' (eqq i (n_.addc (-1)))
    (ite' (geq ((N_.smul 2).addc (-2)) t) (comb ((t.sub N_).smul 2) r) <|
     ite' (eqq t ((N_.smul 2).addc (-1))) (comb (L (-2)) r) <|
     ite' (eqq t (N_.smul 2)) (comb (L (-3)) r) (Fval i J r)) <|
  ite' (eqq t N_) (comb (L (-3)) r) (Fval i J r)

/-- psi: if i < 0 move to the period above (i + h, b + 1), then `psiB` -/
def psi (i J r b : Lin) : Prog Bool :=
  ite' (ltq i (L 0)) (psiB (i.add h_) J r (b.addc 1)) (psiB i J r b)

def S1 : List Lin := [L 1, L 2, n_, n_.addc 1]

/-- cellval: reduce r mod n into [0, n) (shifting J), r2 = 0 gives False -/
def cellval (i J r b : Lin) : Prog Bool :=
  (normmod r n_).bind fun p =>
  ite' (eqq p.1 (L 0)) (.ret false) (psi i (J.addc (-p.2)) p.1 b)

/-- one iteration of rule's loop over s: both cellval tests always run; live accumulates -/
def liveStep (i J r b : Lin) (live : Bool) (s : Lin) : Prog Bool :=
  (ite' (andP (eqq J (L 0)) (ltq r s))
    (cellval ((i.add r).sub s) (L 0) (s.sub r) b)
    (cellval i J (r.sub s) b)).bind fun v1 =>
  (cellval (i.sub s) J (r.add s) b).bind fun v2 => .ret (live || v1 || v2)

/-- eraA240's `rule(i, J, r, b)` (its `prop`) -/
def ruleB (i J r b : Lin) : Prog Bool :=
  (psi i J r b).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) (s : Lin) => acc.bind fun live => liveStep i J r b live s) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (.ret (!live))).bind fun want => .ret (me == want)

inductive Cls where
  | REG | RN | RS

structure Case where
  cls : Cls
  al : Int
  be : Int
  rho : Int

def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 3)
def bb (_ : Case) : Lin := L 0 (B := 1)
def ii (c : Case) : Lin :=
  match c.cls with
  | .REG => L c.al (A := 3)
  | .RN => n_
  | .RS => n_.addc 1

def rule (c : Case) : Prog Bool := ruleB (ii c) (JJ c) (rr c) (bb c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), JJ c, ((N_.smul 4).addc 3).sub (JJ c), rr c, (n_.addc (-1)).sub (rr c), (bb c).addc (-2),
   N_.sub (bb c)] ++
  (match c.cls with
   | .REG => [ii c, (n_.addc (-1)).sub (ii c)]
   | _ => [L 0 (A := 1), L 0 (A := -1)])

/-- cases(): cls in (REG, RN, RS), alpha in range(3) for REG (else 0), beta, rho in range(3) -/
def allCases : List Case :=
  [Cls.REG, Cls.RN, Cls.RS].flatMap fun cl =>
  ((match cl with | .REG => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].map fun rho => ⟨cl, al, be, rho⟩

end
end F1.Fam.EraA240
