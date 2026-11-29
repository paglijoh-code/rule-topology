/-
T238's Theorem P2 (m11/t238_band1/base238.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (M, A, Q, R) as in base235; rows 2n+2 <= a <= 3n+3.  base238 reuses base235's psi (rows <= 2n+1), cellval and
rule with psi2 in place of psi (`ruleG psi2`).  Mutations (MUT) are off in `all` mode and are left out.
-/
import F1.Fam.Base235
namespace F1.Fam.B238
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb)
open F1.Fam.Base235 (L ruleG)

/-- Python `b and p` with b a Python bool already computed (no query when b is false) -/
def andB (b : Bool) (p : Prog Bool) : Prog Bool := if b then p else .ret false

def TWO_N2 : Lin := (n_.smul 2).addc 2

def psi2 (a J r : Lin) : Prog Bool :=
  ite' (ltq a TWO_N2) (Base235.psi a J r) <|
  ite' (geq a ((h_.smul 3).add (L (-2)))) .fail <|
  ite' (eqq a TWO_N2)
    (ite' (andP (geq J (N_.addc 1)) (geq (n_.addc (-4)) J))
      ((mod3 J).bind fun k =>
        if k = 0 then comb (n_.addc (-5)) r else if k = 1 then comb (n_.addc (-6)) r else Base235.psi n_ J r)
      (Base235.psi n_ J r)) <|
  ite' (eqq a (TWO_N2.addc 1))
    ((mod3 J).bind fun k =>
      ite' (andB (decide (k = 0)) (andP (geq (n_.addc (-5)) J) (eqq r (n_.addc (-3))))) (.ret true) <|
      ite' (andB (decide (k = 1)) (andP (geq J (N_.addc 1)) (andP (geq (n_.addc (-4)) J) (eqq r (n_.addc (-4))))))
        (.ret true) <|
      Base235.psi (n_.addc 1) J r) <|
  let i := a.sub (h_.smul 2)
  ite' (eqq J (a.sub (h_.add (N_.addc 5))))
    (orP (andP (geq r (L 3)) (andP (geq (n_.addc (-8)) r) (mod3eq r 0))) (eqq r (n_.addc (-1)))) <|
  ite' (eqq J (a.sub (h_.add (N_.addc 4)))) (comb (L (-2)) r) <|
  ite' (andP (eqq i (L 0)) (andP (mod3eq J 0) (geq (N_.addc (-2)) J)))
    ((mod3 r).bind fun k =>
      if k = 0 then andP (geq r (L 3)) (geq ((J.smul 2).addc (-3)) r)
      else if k = 1 then orP (andP (geq r ((J.smul 2).addc 1)) (geq (n_.addc (-7)) r)) (eqq r (n_.addc (-1)))
      else .ret false) <|
  ite' (andP (eqq i (n_.addc (-4))) (geq (N_.addc (-3)) J))
    (ite' (geq (N_.addc (-4)) J) (comb ((J.smul 2).addc 5) r) (comb (L (-1)) r)) <|
  ite' (andP (eqq i (n_.addc (-1))) (andP (geq J N_) (geq (n_.addc (-5)) J)))
    ((mod3 J).bind fun k =>
      if k = 2 then comb (n_.addc (-5)) r else if k = 0 then comb (n_.addc (-6)) r else Base235.psi (a.sub h_) J r) <|
  Base235.psi (a.sub h_) J r

inductive Cls where
  | RN2 | RS2 | B2

structure Case where
  cls : Cls
  al : Int
  be : Int
  rho : Int

def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 3)
def ii (c : Case) : Lin := L c.al (A := 3)
def aa (c : Case) : Lin :=
  match c.cls with
  | .RN2 => TWO_N2
  | .RS2 => TWO_N2.addc 1
  | .B2 => (h_.smul 2).add (ii c)

def rule (c : Case) : Prog Bool := ruleG psi2 (aa c) (JJ c) (rr c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), JJ c, rr c, (n_.addc (-1)).sub (rr c)] ++
  (match c.cls with
   | .B2 => [ii c, (n_.addc (-1)).sub (ii c)]
   | _ => [L 0 (A := 1), L 0 (A := -1)]) ++
  [(aa c).sub (JJ c)]

/-- base238.cases(): class in (RN2, RS2, B2), alpha in range(3) for B2 (else 0), beta, rho in range(3) -/
def allCases : List Case :=
  [Cls.RN2, Cls.RS2, Cls.B2].flatMap fun cl =>
  ((match cl with | .B2 => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].map fun rho => ⟨cl, al, be, rho⟩

end
end F1.Fam.B238
