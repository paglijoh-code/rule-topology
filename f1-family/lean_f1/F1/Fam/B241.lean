/-
T241's Theorem E1 (m11/t241_period/base241.py, `all` mode = the 324 cases, run there in slices `all K/S`), transcribed
query by query.  Hand-written.  Unknowns (z0..z4) = (M, A, Q, R, T): n = 6M+5, i = 6A+alpha, J = 3Q+beta, r = 6R+rho,
P = 3T+pi.  base241 is self-contained (its own copies of T235's top / sparse row / F); its ge, lt, eq, normmod and comb
are query for query those of F1.G / F1.Fam.B44.  Mutations (MUT) are off in `all` mode and are left out.
-/
import F1.Fam.B44
namespace F1.Fam.B241
noncomputable section
open F1.G
open F1.Fam.B44 (comb)

/-- base241's L(c, M, A, Q, R, T) -/
def L (c : Int) (M A Q R T : Int := 0) : Lin := ⟨c, M, A, Q, R, T, 0⟩
def n_ : Lin := L 5 6
def N_ : Lin := L 2 3
def h_ : Lin := L 7 6

/-- `mod2(x)`: asserts every unknown coefficient is even (else `fail`), returns c % 2 (a plain value, no query) -/
def mod2 (x : Lin) : Prog Int :=
  if x.z0 % 2 = 0 ∧ x.z1 % 2 = 0 ∧ x.z2 % 2 = 0 ∧ x.z3 % 2 = 0 ∧ x.z4 % 2 = 0 ∧ x.z5 % 2 = 0 then .ret (x.c % 2) else .fail

/-- `half(x)`: asserts every coefficient (constant included) is even, returns x / 2 -/
def half (x : Lin) : Prog Lin :=
  if x.c % 2 = 0 ∧ x.z0 % 2 = 0 ∧ x.z1 % 2 = 0 ∧ x.z2 % 2 = 0 ∧ x.z3 % 2 = 0 ∧ x.z4 % 2 = 0 ∧ x.z5 % 2 = 0 then
    .ret ⟨x.c / 2, x.z0 / 2, x.z1 / 2, x.z2 / 2, x.z3 / 2, x.z4 / 2, x.z5 / 2⟩
  else .fail

/-- the copy-row test `all(c % 6 == 0 for c in x6)` (plain Python, no query) -/
def div6 (x : Lin) : Bool :=
  decide (x.c % 6 = 0 ∧ x.z0 % 6 = 0 ∧ x.z1 % 6 = 0 ∧ x.z2 % 6 = 0 ∧ x.z3 % 6 = 0 ∧ x.z4 % 6 = 0 ∧ x.z5 % 6 = 0)
def div6L (x : Lin) : Lin := ⟨x.c / 6, x.z0 / 6, x.z1 / 6, x.z2 / 6, x.z3 / 6, x.z4 / 6, x.z5 / 6⟩

def Fval (i J r : Lin) : Prog Bool :=
  ite' (ltq i n_) ((normmod ((J.sub i).sub (L 1)) N_).bind fun p => comb ((p.1.smul 2).addc (-1)) r)
    ((eqq i n_).bind fun e =>
      (normmod (J.addc (if e then 0 else -1)) N_).bind fun p => comb ((p.1.smul 2).addc (-2)) r)

/-- (-1, -2, 0)[k] -/
def gc (k : Int) : Int := if k = 0 then -1 else if k = 1 then -2 else 0

def Gof (i : Lin) : Prog Lin :=
  ite' (eqq i n_) (.ret (L (-3))) ((mod3 i).bind fun k => .ret ((n_.sub i).addc (gc k)))

def front (i : Lin) : Prog Lin := ite' (ltq i n_) (.ret (i.addc 1)) (.ret (n_.addc (-1)))

def top (i J r : Lin) : Prog Bool :=
  (front i).bind fun f =>
  ite' (geq J f) (Fval i J r) <|
  (Gof i).bind fun g0 =>
  let g := g0.add (J.smul 2)
  ite' (geq (n_.addc (-4)) g) (comb g r) <|
  let t := i.sub J
  ite' (eqq t (L 0)) (comb (L (-3)) r) <|
  (mod3 t).bind fun k =>
  if k = 1 then comb (L (-2)) r else if k = 2 then comb (L (-1)) r else comb (n_.addc (-4)) r

def sparse (J r : Lin) : Prog Bool :=
  ite' (eqq J (L 0)) (.ret false) <|
  ite' (geq N_ J)
    (ite' (eqq r ((J.smul 2).addc (-1))) (.ret true) <| andP (eqq r (n_.addc (-1))) (mod3eq J 1)) <|
  ite' (geq (n_.addc (-1)) J)
    (let mu := (J.smul 2).sub n_
     ite' (andP (geq r (L 1)) (andP (geq mu r) (mod3eq (r.sub mu) 0))) (.ret true) <|
     andP (geq r (n_.addc (-2))) (andP (geq r (mu.addc 4)) (mod3eq ((r.sub mu).sub (L 1)) 0)))
  (Fval (n_.addc 1) J r)

def removed0 (P J r : Lin) : Prog Bool :=
  let x := n_.sub r
  (mod2 x).bind fun m => if m ≠ 0 then .ret false else
  (half x).bind fun k =>
  ite' (notP (andP (geq k (L 1)) (andP (geq P k) (mod3eq ((J.add k).addc (-2)) 0)))) (.ret false) <|
  ite' (eqq k (L 1)) (geq (N_.addc (-4)) J) (geq ((N_.addc 1).sub k) J)

def added1 (P J r : Lin) : Prog Bool :=
  let x := (n_.addc (-1)).sub r
  let second : Prog Bool :=
    let y := (n_.addc (-2)).sub r
    (mod2 y).bind fun m => if m ≠ 0 then .ret false else
    (half y).bind fun k =>
    ite' (andP (geq k (L 1)) (andP (geq P k) (andP (mod3eq ((J.add k).addc (-2)) 0)
        (andP (geq ((n_.addc (-3)).sub k) J) (geq (J.add k) (N_.addc 3)))))) (.ret true) (.ret false)
  (mod2 x).bind fun m => if m ≠ 0 then second else
  (half x).bind fun k =>
  ite' (andP (geq k (L 1)) (andP (geq P k) (andP (mod3eq ((J.add k).addc (-1)) 0) (geq ((n_.addc (-4)).sub k) J))))
    (.ret true) second

/-- (1, 0, 2)[off] -/
def boff (k : Int) : Int := if k = 0 then 1 else if k = 1 then 0 else 2

/-- the track of psiP (rows i < n, u = J - i >= N - P) -/
def track (P i J r u : Lin) : Prog Bool :=
  ite' (geq u (N_.addc 1)) (Fval i J r) <|
  (ite' (eqq u N_) (comb (L (-3)) r) <|
   ite' (eqq u (N_.addc (-1))) (comb (L (-2)) r) <|
   ite' (geq u ((N_.sub P).addc 1)) (comb (u.smul 2) r) <|
   andP (comb ((u.smul 2).addc (-3)) r) (notP (eqq r ((u.smul 2).addc 1)))).bind fun v =>
  ite' (andP (eqq i (L 0)) (removed0 P J r)) (.ret false) (.ret v)

/-- the copy rows of psiP: returns (v, g0) -/
def copy (P i J r g0 : Lin) : Prog (Option Bool × Lin) :=
  let x6 := (n_.addc (-4)).sub i
  if div6 x6 then
    let j := div6L x6
    ite' (andP (geq j (L 0)) (geq P ((j.smul 3).addc 2)))
      (ite' (geq ((N_.addc (-4)).sub (j.smul 3)) J)
        ((comb ((g0.addc 3).add (J.smul 2)) r).bind fun v => .ret (some v, g0.addc 3)) <|
       ite' (eqq J ((N_.addc (-3)).sub (j.smul 3)))
        ((comb (L (-1)) r).bind fun v => .ret (some v, g0.addc 3))
        (.ret (none, g0)))
      (.ret (none, g0))
  else .ret (none, g0)

/-- rows 0 .. n of psiP -/
def rows (P i J r : Lin) : Prog Bool :=
  (Gof i).bind fun g00 =>
  (copy P i J r g00).bind fun cv =>
  let g0 := cv.2
  let x := (n_.addc (-6)).sub ((i.sub ((n_.addc 1).sub P)).smul 2)
  let b0 := (N_.addc 2).sub P
  let bcond := g0.add (J.smul 2)
  (ite' (andP (geq i ((n_.addc 1).sub P)) (andP (geq J b0) (andP (geq ((n_.addc (-3)).sub P) J)
        (geP (bcond.sub (x.addc 3))))))
    ((mod3 (J.sub b0)).bind fun off => (comb (x.addc (boff off)) r).bind fun v => .ret (some v))
    (.ret cv.1)).bind fun v1 =>
  (ite' (andP (geq J ((n_.addc (-2)).sub P)) (andP (geq (n_.addc (-4)) J) (geq i (J.addc 4))))
    ((comb (((J.sub i).smul 2).add (n_.addc 2)) r).bind fun v => .ret (some v))
    (.ret v1)).bind fun v2 =>
  (match v2 with | some b => Prog.ret b | none => top i J r).bind fun v =>
  ite' (andP (eqq i (L 0)) (removed0 P J r)) (.ret false) (.ret v)

def psiP (P i J r : Lin) : Prog Bool :=
  let u := J.sub i
  ite' (andP (ltq i n_) (geq u (N_.sub P))) (track P i J r u) <|
  ite' (geq n_ i) (rows P i J r) <|
  orP (sparse J r) (added1 P J r)

def cellval (P i J r : Lin) : Prog Bool :=
  (ite' (ltq i (L 0)) (.ret (P.addc (-1), i.add h_)) (.ret (P, i))).bind fun Pi =>
  (normmod r n_).bind fun p =>
  ite' (eqq p.1 (L 0)) (.ret false) (psiP Pi.1 Pi.2 (J.addc (-p.2)) p.1)

def S1 : List Lin := [L 1, L 2, n_, n_.addc 1]

def stepP (P i J r s : Lin) (live : Bool) : Prog Bool :=
  (ite' (andP (eqq J (L 0)) (ltq r s)) (cellval P ((i.add r).sub s) (L 0) (s.sub r))
     (cellval P i J (r.sub s))).bind fun b1 =>
  (cellval P (i.sub s) J (r.add s)).bind fun b2 => .ret (live || b1 || b2)

def ruleP (P i J r : Lin) : Prog Bool :=
  (psiP P i J r).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) s => acc.bind (stepP P i J r s)) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (notP (.ret live))).bind fun want => .ret (me == want)

structure Case where
  al : Int
  be : Int
  rho : Int
  pi : Int

def ii (c : Case) : Lin := L c.al (A := 6)
def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 6)
def PP (c : Case) : Lin := L c.pi (T := 3)

def rule (c : Case) : Prog Bool := ruleP (PP c) (ii c) (JJ c) (rr c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), ii c, (n_.addc 1).sub (ii c), JJ c, (n_.add (N_.addc 2)).sub (JJ c), rr c, (n_.addc (-1)).sub (rr c),
   (PP c).addc (-3), (N_.addc (-2)).sub (PP c)]

/-- base241.cases(): alpha in range(6), beta in range(3), rho in range(6), pi in range(3) (all 324; Python runs slices) -/
def allCases : List Case :=
  [0, 1, 2, 3, 4, 5].flatMap fun al => [0, 1, 2].flatMap fun be => [0, 1, 2, 3, 4, 5].flatMap fun rho =>
  [0, 1, 2].map fun pi => ⟨al, be, rho, pi⟩

end
end F1.Fam.B241
