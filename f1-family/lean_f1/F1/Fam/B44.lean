/-
T44's bulk rule (m11/t44_F1table/bulk44.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (z0, z1, z2, z3) = (M, R, Q, I); n = 6M + 5, N = 3M + 2, h = 6M + 7.  The mutation switches (MUT) are off in
`all` mode and are left out.  `rule c` is bulk44's `rule(fld, base)` for `base = base_case(fld, rho, th)`, `cons c` its
constraint list; the family theorem (F1/Gen3/B44/Cases.lean) states `Holds (rule c) (cons c)` for each of the 27 cases
of `run_all`, i.e. bulk44's `prop(Conc(pt))` is True at every integer point pt of the case, which is what
`lp44.prove(...) == "OK"` claims.
-/
import F1.G.Py
namespace F1.Fam.B44
noncomputable section
open F1.G

/-- bulk44's L(c, M, R, Q, I) -/
def L (c : Int) (M R Q I : Int := 0) : Lin := ⟨c, M, R, Q, I, 0, 0⟩
def n_ : Lin := L 5 6
def N_ : Lin := L 2 3
def h_ : Lin := L 7 6

def comb (m r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    (ite' (andP (mod3eq (r.sub m) 0) (geP (m.sub r))) (.ret true)
      (andP (mod3eq ((r.sub m).sub (L 1)) 0) (geP (r.sub (m.addc 4)))))
    (.ret false)

def oddl (K : Lin) : Prog Lin := (normmod K N_).bind fun p => .ret ((p.1.smul 2).addc (-1))

inductive Fld where
  | F | PL | PR

def labelF (i w : Lin) : Prog Lin :=
  ite' (geP ((n_.sub (L 1)).sub i)) (.ret ((w.smul 2).addc (-1)))
    ((normmod (w.addc 2) N_).bind fun p => .ret ((p.1.smul 2).addc (-2)))

def labelPR (K : Lin) : Prog Lin :=
  ite' (geP ((n_.sub (L 1)).sub K)) (oddl K) <|
  ite' (eqq K n_) (.ret (L (-2))) (.ret (L (-3)))

def labelPL (K : Lin) : Prog Lin :=
  ite' (geP (N_.sub K)) ((normmod K N_).bind fun p => .ret ((p.1.smul 2).addc (-2))) <|
  ite' (eqq K (N_.addc 1)) (.ret (L (-3))) (oddl (K.sub (N_.addc 2)))

def labelP : Fld → Lin → Prog Lin
  | .PL => labelPL
  | _ => labelPR

/-- the rest of `read` for F, from i2 and the unnormalised w2 -/
def readF2 (i2 w2 r2 : Lin) : Prog Bool :=
  (normmod w2 N_).bind fun q => (labelF i2 q.1).bind fun l => comb l r2

def read (fld : Fld) (r i w sa sd : Lin) : Prog Bool :=
  (normmod (r.add sd) n_).bind fun p =>
  let r2 := p.1
  let dJ := -p.2
  match fld with
  | .F =>
    ite' (geP ((L (-1)).sub (i.sub sa)))
      (readF2 ((i.sub sa).add h_) (((w.addc dJ).add sa).sub (h_.smul 1)) r2)
      (readF2 (i.sub sa) (((w.addc dJ).add sa).sub (h_.smul 0)) r2)
  | fld =>
    (normmod ((w.addc dJ).add sa) h_).bind fun q => (labelP fld q.1).bind fun l => comb l r2

def S1 : List Lin := [L 1, L 2, n_, n_.addc 1]
def READS : List (Lin × Lin) := S1.map (fun s => (L 0, s.smul (-1))) ++ S1.map (fun s => (s, s))

def label : Fld → Lin → Lin → Prog Lin
  | .F, i, w => labelF i w
  | fld, _, w => labelP fld w

/-- bulk44's `rule(fld, base)` -/
def ruleB (fld : Fld) (r i w : Lin) : Prog Bool :=
  (label fld i w).bind fun l => (comb l r).bind fun me =>
  (andP (geP (r.addc (-1))) (notP (anyP (READS.map fun sw => read fld r i w sw.1 sw.2)))).bind fun want =>
  .ret (me == want)

structure Case where
  fld : Fld
  rho : Int
  th : Int

/-- base_case(fld, rho, th): (r, i, w) -/
def rr (c : Case) : Lin := L c.rho (R := 3)
def ww (c : Case) : Lin := L c.th (Q := 3)
def ii (_ : Case) : Lin := L 0 (I := 1)   -- unused for P_L, P_R (Python passes None there)

def rule (c : Case) : Prog Bool := ruleB c.fld (rr c) (ii c) (ww c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), rr c, (n_.sub (L 1)).sub (rr c)] ++
  match c.fld with
  | .F => [ww c, (N_.sub (L 1)).sub (ww c), ii c, (h_.sub (L 1)).sub (ii c)]
  | _ => [ww c, (h_.sub (L 1)).sub (ww c)]

/-- run_all's enumeration: fld in (F, PL, PR), rho in range(3), th in range(3) -/
def allCases : List Case :=
  [Fld.F, Fld.PL, Fld.PR].flatMap fun f => [0, 1, 2].flatMap fun rho => [0, 1, 2].map fun th => ⟨f, rho, th⟩

end
end F1.Fam.B44
