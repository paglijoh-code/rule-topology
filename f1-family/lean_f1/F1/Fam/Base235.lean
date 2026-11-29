/-
T235's Theorem P (m11/t235_corner/base235.py, `all` mode), transcribed query by query.  Hand-written.
Unknowns (z0, z1, z2, z3) = (M, A, Q, R); n = 6M + 5.  Also the base of T238 (base238.py reuses psi, Fval, cellval's shape).
Mutations (MUT) are off in `all` mode and are left out.  (The zone part of T235 is also proved, against F1/Defs.lean's
Psi, by F1/ZoneCell.lean; this family states exactly the Python statement.)
-/
import F1.Fam.B44
namespace F1.Fam.Base235
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb)

/-- base235's L(c, M, A, Q, R) -/
def L (c : Int) (M A Q R : Int := 0) : Lin := ⟨c, M, A, Q, R, 0, 0⟩

def Fval (i J r : Lin) : Prog Bool :=
  ite' (ltq i n_) ((normmod ((J.sub i).sub (L 1)) N_).bind fun p => comb ((p.1.smul 2).addc (-1)) r)
    ((eqq i n_).bind fun e =>
      (normmod (J.addc (if e then 0 else -1)) N_).bind fun p => comb ((p.1.smul 2).addc (-2)) r)

/-- (-1, -2, 0)[k] -/
def gc (k : Int) : Int := if k = 0 then -1 else if k = 1 then -2 else 0

def Gof (a : Lin) : Prog Lin :=
  ite' (eqq a n_) (.ret (L (-3))) ((mod3 a).bind fun k => .ret ((n_.sub a).addc (gc k)))

def front (a : Lin) : Prog Lin := ite' (ltq a n_) (.ret (a.addc 1)) (.ret (n_.addc (-1)))

def top (a i J r : Lin) : Prog Bool :=
  (front a).bind fun f =>
  ite' (geq J f) (Fval i J r) <|
  (Gof a).bind fun g0 =>
  let g := g0.add (J.smul 2)
  ite' (geq (n_.addc (-4)) g) (comb g r) <|
  let t := a.sub J
  ite' (eqq t (L 0)) (comb (L (-3)) r) <|
  (mod3 t).bind fun k =>
  if k = 1 then comb (L (-2)) r else if k = 2 then comb (L (-1)) r else comb (n_.addc (-4)) r

def psi (a J r : Lin) : Prog Bool :=
  ite' (ltq a (L 0)) (.ret false) <|
  ite' (andP (geq a (n_.smul 2)) (geq a ((n_.smul 2).addc 2))) .fail <|
  ite' (ltq a (n_.addc 1)) (top a a J r) <|
  ite' (eqq a (n_.addc 1))
    (ite' (eqq J (L 0)) (.ret false) <|
     ite' (geq N_ J)
       (ite' (eqq r ((J.smul 2).sub (L 1))) (.ret true) <|
        andP (eqq r (n_.addc (-1))) (mod3eq J 1)) <|
     ite' (geq (n_.addc (-1)) J)
       (let mu := (J.smul 2).sub n_
        ite' (andP (geq r (L 1)) (andP (geq mu r) (mod3eq (r.sub mu) 0))) (.ret true) <|
        andP (geq r (n_.addc (-2))) (andP (geq r (mu.addc 4)) (mod3eq ((r.sub mu).sub (L 1)) 0)))
     (Fval (n_.addc 1) J r)) <|
  let a1 := a.sub h_
  ite' (eqq J (a.sub (N_.addc 4))) (andP (comb (L (-2)) r) (notP (eqq r (n_.addc (-3))))) <|
  ite' (eqq J (a.sub (N_.addc 3))) (comb (L (-3)) r) <|
  (top a1 a1 J r).bind fun v =>
  ite' (andP (eqq a (n_.addc 2)) (andP (mod3eq J 1) (andP (geq J (L 1)) (andP (geq (N_.sub (L 4)) J)
      (eqq r (n_.addc (-2))))))) (.ret false) (.ret v)

def S1 : List Lin := [L 1, L 2, n_, n_.addc 1]

/-- base235's cellval, for a given Psi -/
def cellvalG (ps : Lin → Lin → Lin → Prog Bool) (a J r : Lin) : Prog Bool :=
  (normmod r n_).bind fun p =>
  ite' (eqq p.1 (L 0)) (.ret false) (ps a (J.addc (-p.2)) p.1)

/-- one move s of the rule's loop: the read (a, d - s) (or its reflection), then (a - s, d + s); live is or-ed -/
def stepG (ps : Lin → Lin → Lin → Prog Bool) (a J r s : Lin) (live : Bool) : Prog Bool :=
  (ite' (andP (eqq J (L 0)) (ltq r s)) (cellvalG ps ((a.add r).sub s) (L 0) (s.sub r))
     (cellvalG ps a J (r.sub s))).bind fun b1 =>
  (cellvalG ps (a.sub s) J (r.add s)).bind fun b2 => .ret (live || b1 || b2)

/-- base235's (and base238's) `rule(a, J, r)` for a given Psi: me == (r >= 1 and not live) -/
def ruleG (ps : Lin → Lin → Lin → Prog Bool) (a J r : Lin) : Prog Bool :=
  (ps a J r).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) s => acc.bind (stepG ps a J r s)) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (notP (.ret live))).bind fun want => .ret (me == want)

inductive Cls where
  | TOP | RN | RS | BOT

structure Case where
  cls : Cls
  al : Int
  be : Int
  rho : Int

def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 3)
def aa (c : Case) : Lin :=
  match c.cls with
  | .TOP => L c.al (A := 3)
  | .RN => n_
  | .RS => n_.addc 1
  | .BOT => h_.add (L c.al (A := 3))

def rule (c : Case) : Prog Bool := ruleG psi (aa c) (JJ c) (rr c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), JJ c, rr c, (n_.addc (-1)).sub (rr c)] ++
  match c.cls with
  | .TOP => [L c.al (A := 3), (n_.addc (-1)).sub (L c.al (A := 3)), ((L c.al (A := 3)).addc 1).addc 1 |>.sub (JJ c)]
  | .RN => [L 0 (A := 1), L 0 (A := -1), ((n_.addc (-1)).addc 1).sub (JJ c)]
  | .RS => [L 0 (A := 1), L 0 (A := -1), (n_.addc 1).sub (JJ c)]
  | .BOT => [L c.al (A := 3), (n_.addc (-1)).sub (L c.al (A := 3)), (aa c).sub (JJ c)]

/-- base235.cases(): class in (TOP, RN, RS, BOT), alpha in range(3) for TOP, BOT (else 0), beta, rho in range(3) -/
def allCases : List Case :=
  [Cls.TOP, Cls.RN, Cls.RS, Cls.BOT].flatMap fun cl =>
  ((match cl with | .TOP => [0, 1, 2] | .BOT => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].map fun rho => ⟨cl, al, be, rho⟩

end
end F1.Fam.Base235
