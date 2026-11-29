/-
T239's Theorem P3 (m11/t239_band/base239.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (M, A, Q, R) as in base235; rows 3n+4 <= a <= 4n+5.  base239 reuses base238's psi2 (rows <= 3n+3) and the
rule of base235 with psi3 in place of psi (`ruleG psi3`).  Mutations (MUT) are off in `all` mode and are left out.
-/
import F1.Fam.B238
namespace F1.Fam.B239
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb)
open F1.Fam.Base235 (L ruleG)
open F1.Fam.B238 (psi2 TWO_N2)

def R3N : Lin := (n_.smul 3).addc 4

/-- the loop `for ii, l1, l2 in ((-2, -5, -6), (-1, -7, -8))` of psi3: a hit with k = mod3(J) not in (1, 2) goes on to the
next tuple; after the loop, `psi2(a - h)` -/
def bars (a i J r : Lin) : List (Int × Int × Int) → Prog Bool
  | [] => psi2 (a.sub h_) J r
  | (ii, l1, l2) :: rest =>
    ite' (andP (eqq i (n_.addc ii)) (andP (geq J (N_.addc (-1))) (geq (n_.addc (-6)) J)))
      ((mod3 J).bind fun k =>
        if k = 1 then comb (n_.addc l1) r else if k = 2 then comb (n_.addc l2) r else bars a i J r rest)
      (bars a i J r rest)

def psi3 (a J r : Lin) : Prog Bool :=
  ite' (ltq a R3N) (psi2 a J r) <|
  ite' (geq a ((n_.smul 4).addc 6)) .fail <|
  ite' (eqq a R3N)
    (ite' (andP (geq J N_) (geq (n_.addc (-5)) J))
      ((mod3 J).bind fun k =>
        if k = 2 then comb (n_.addc (-7)) r else if k = 0 then comb (n_.addc (-8)) r else psi2 TWO_N2 J r)
      (psi2 TWO_N2 J r)) <|
  ite' (eqq a (R3N.addc 1))
    ((mod3 J).bind fun k =>
      ite' (B238.andB (decide (k = 2)) (andP (geq (n_.addc (-6)) J) (eqq r (n_.addc (-5))))) (.ret true) <|
      ite' (B238.andB (decide (k = 0)) (andP (geq J (N_.addc 1)) (andP (geq (n_.addc (-5)) J) (eqq r (n_.addc (-6))))))
        (.ret true) <|
      psi2 (TWO_N2.addc 1) J r) <|
  let i := a.sub (h_.smul 3)
  ite' (eqq J (a.sub ((h_.smul 2).add (N_.addc 6))))
    (andP (comb (n_.addc (-10)) r) (notP (eqq r (n_.addc (-6))))) <|
  ite' (eqq J (a.sub ((h_.smul 2).add (N_.addc 5)))) (comb (n_.addc (-5)) r) <|
  ite' (andP (eqq i (L 0)) (andP (mod3eq J 2) (geq (N_.addc (-3)) J)))
    (andP (comb ((J.smul 2).addc (-3)) r) (notP (eqq r (n_.addc (-6))))) <|
  bars a i J r [(-2, -5, -6), (-1, -7, -8)]

inductive Cls where
  | RN3 | RS3 | B3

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
  | .RN3 => R3N
  | .RS3 => R3N.addc 1
  | .B3 => (h_.smul 3).add (ii c)

def rule (c : Case) : Prog Bool := ruleG psi3 (aa c) (JJ c) (rr c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), JJ c, rr c, (n_.addc (-1)).sub (rr c)] ++
  (match c.cls with
   | .B3 => [ii c, (n_.addc (-1)).sub (ii c)]
   | _ => [L 0 (A := 1), L 0 (A := -1)]) ++
  [(aa c).sub (JJ c)]

/-- base239.cases(): class in (RN3, RS3, B3), alpha in range(3) for B3 (else 0), beta, rho in range(3) -/
def allCases : List Case :=
  [Cls.RN3, Cls.RS3, Cls.B3].flatMap fun cl =>
  ((match cl with | .B3 => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].map fun rho => ⟨cl, al, be, rho⟩

end
end F1.Fam.B239
