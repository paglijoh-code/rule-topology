/-
T240's Theorem U (m11/t240_shift/eraU240.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (M, A, Q, R, B) as in eraA240, but b = 3B + gamma.  eraU240 imports L, n_, N_, h_, normmod, comb, oddl, Fval, S1
from eraA240 (here from EraA240); its cellval/rule are textually eraA240's but call its own psi, so they are rewritten.
Mutations (MUT) are off in `all` mode and are left out.  `right` mode (RIGHT) is covered by `consG true`.  lib240 appears
only in `sanity`, so is not transcribed.
-/
import F1.Fam.EraA240
namespace F1.Fam.EraU240
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb oddl)
open F1.Fam.EraA240 (L Fval S1 Cls)

/-- W(m): r >= 1 and ((r = m mod 3 and r <= m) or (r = m+1 mod 3 and r >= m+7)) -/
def Wc (m r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    (ite' (andP (mod3eq (r.sub m) 0) (geP (m.sub r))) (.ret true)
      (andP (mod3eq ((r.sub m).sub (L 1)) 0) (geP (r.sub (m.addc 7)))))
    (.ret false)

/-- psi for b >= 2 is eraA240's (which itself re-tests i < 0); the rest is Psi^B with the last bar row -/
def psiB (i J r b : Lin) : Prog Bool :=
  ite' (geq b (L 2)) (F1.Fam.EraA240.psi i J r b) <|
  let t := J.sub i
  let T := (b.add (N_.smul 2)).addc (-1)
  let tau := b.addc (-5)
  let beta := (h_.add b).addc (-1)
  let rest : Prog Bool :=
    ite' (geq ((N_.smul 2).addc (-2)) t) (comb ((t.sub N_).smul 2) r) <|
    ite' (eqq t ((N_.smul 2).addc (-1))) (comb (L (-2)) r) <|
    ite' (eqq t (N_.smul 2)) (comb (L (-3)) r) (Fval i J r)
  ite' (geq (L (-2)) t)
    (ite' (geq ((L (-5)).sub N_) t)
      (ite' (geq i beta) ((oddl ((t.add h_).addc 2)).bind fun m => comb m r) (comb ((h_.add t).smul 2) r)) <|
     ite' (eqq t ((L (-4)).sub N_)) (comb (L (-2)) r) <|
     ite' (eqq t ((L (-3)).sub N_)) (comb (L (-3)) r) <|
     ite' (ltq t tau) ((oddl (t.addc 2)).bind fun m => comb m r) <|
     ite' (eqq t tau) (Wc (((n_.add (b.smul 2))).addc (-8)) r) <|
     ite' (geq (L (-5)) t) (comb ((((t.add N_).addc 3)).smul 2) r) <|
     ite' (eqq t (L (-4))) (comb (L (-2)) r) <|
     ite' (eqq t (L (-3))) (comb (L (-3)) r) (comb (L (-1)) r)) <|
  ite' (eqq i n_)
    (ite' (geq (N_.addc (-2)) t) ((oddl (t.addc 2)).bind fun m => comb m r) (Fval i J r)) <|
  ite' (eqq i (n_.addc 1))
    (ite' (geq ((N_.smul 2).addc (-2)) t) ((oddl (t.addc 2)).bind fun m => comb m r) (Fval i J r)) <|
  ite' (geq (N_.addc (-2)) t)
    (ite' (ltq i b) (comb (t.smul 2) r) ((oddl (t.addc 2)).bind fun m => comb m r)) <|
  ite' (eqq t (N_.addc (-1))) (comb (L (-2)) r) <|
  ite' (geq (n_.addc (-2)) i)
    (ite' (eqq t N_) (comb (L (-3)) r) <|
     ite' (ltq t T) (Fval i J r) <|
     ite' (eqq t T) (Wc ((n_.add (b.smul 2)).addc (-6)) r) rest)
    rest

/-- psi: if i < 0 move to the period above (i + h, b + 1), then `psiB` -/
def psi (i J r b : Lin) : Prog Bool :=
  ite' (ltq i (L 0)) (psiB (i.add h_) J r (b.addc 1)) (psiB i J r b)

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

/-- eraU240's `rule(i, J, r, b)` (its `prop`) -/
def ruleB (i J r b : Lin) : Prog Bool :=
  (psi i J r b).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) (s : Lin) => acc.bind fun live => liveStep i J r b live s) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (.ret (!live))).bind fun want => .ret (me == want)

structure Case where
  cls : Cls
  al : Int
  be : Int
  rho : Int
  ga : Int

def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 3)
def bb (c : Case) : Lin := L c.ga (B := 3)
def ii (c : Case) : Lin :=
  match c.cls with
  | .REG => L c.al (A := 3)
  | .RN => n_
  | .RS => n_.addc 1

def rule (c : Case) : Prog Bool := ruleB (ii c) (JJ c) (rr c) (bb c)

/-- base_case's constraints; `right` = RIGHT[0] (False in `all` mode) -/
def consG (right : Bool) (c : Case) : List Lin :=
  let Jlo := if right then (N_.smul 4).addc 4 else L 0
  let Jhi := if right then (N_.smul 5).addc 3 else (N_.smul 4).addc 3
  [L (-1) (M := 1), (JJ c).sub Jlo, Jhi.sub (JJ c), rr c, (n_.addc (-1)).sub (rr c),
   ((bb c).add N_).addc (-3), N_.sub (bb c)] ++
  (match c.cls with
   | .REG => [ii c, (n_.addc (-1)).sub (ii c)]
   | _ => [L 0 (A := 1), L 0 (A := -1)])

def cons (c : Case) : List Lin := consG false c

/-- `right` mode: base_case with RIGHT[0] = True (4N+4 <= J <= 5N+3), same cases -/
def consR (c : Case) : List Lin := consG true c

/-- cases(): cls in (REG, RN, RS), alpha in range(3) for REG (else 0), beta, rho, gamma in range(3) -/
def allCases : List Case :=
  [Cls.REG, Cls.RN, Cls.RS].flatMap fun cl =>
  ((match cl with | .REG => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].flatMap fun rho => [0, 1, 2].map fun ga => ⟨cl, al, be, rho, ga⟩

/-- `right` mode's cases: the same list -/
def allCasesR : List Case := allCases

end
end F1.Fam.EraU240
