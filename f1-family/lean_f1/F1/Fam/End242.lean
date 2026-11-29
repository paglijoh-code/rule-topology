/-
T242's end of the k = 1 band (m11/t242_end/end242.py), transcribed query by query.  Hand-written.
Unknowns (M, A, Q, R, B) as in eraA240/eraU240; b = 3B + gamma.  L, n_, N_, h_, comb, Fval, S1 come from eraA240 (here
EraA240 / B44); Wc and psi from eraU240 (EU.psi).  eraA240's ge/lt/eq are `geq`/`ltq`/`eqq`.  Mutations (MUT) are off in
`all` mode and are left out; `sanity` / `mutate` / numpy parts are not transcribed.
MODE[0] of Python is three separate sets of theorem inputs:
  "zone"    (python `all`)     : rule / cons / allCases
  "right"                      : rule / consR / allCasesR
  "compare"                    : ruleC (= cmp) / consC / allCasesC
all via `consG mode`.
-/
import F1.Fam.EraU240
namespace F1.Fam.End242
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_ comb)
open F1.Fam.EraA240 (L Fval S1 Cls)
open F1.Fam.EraU240 (Wc)

/-- a plain Python bool already computed, `and` a query -/
def andB (b : Bool) (p : Prog Bool) : Prog Bool := if b then p else .ret false

/-- lib228.phicode / corner235.philab: first matching 'put' wins; `which` = 1 or 2 -/
def phi (which : Nat) (b t J r : Lin) : Prog Bool :=
  let e := if which = 1 then (N_.addc (-2)).sub t else (L (-5)).sub t
  let qb := if which = 1 then (L 3).sub b else ((L 4).sub b).sub (N_.smul 4)
  (normmod e h_).bind fun sk =>
  let s := sk.1
  let q := qb.addc (-sk.2)
  (geq (L 0) q).bind fun q0 =>
  let n2 := n_.smul 2
  let s2 := s.smul 2
  let sel : Prog (Lin × Nat) :=
    ite' (geq (N_.addc (-1)) s)
      (ite' (geq (((J.add s).add q).sub N_) (L 0))
        (ite' (geq s (L 1)) (.ret ((((n_.sub s2).addc (-2)), 0))) (.ret (L (-1), 0)))
        (.ret ((n_.sub s2).addc (-5), 0))) <|
    ite' (eqq s N_) (.ret (L (-1), 0)) <|
    ite' (andB q0 (geq (N_.smul 2) s)) (.ret ((n2.sub s2).addc (-3), 0)) <|
    ite' (andB q0 (eqq s ((N_.smul 2).addc 1))) (.ret (L (-3), 0)) <|
    ite' (.ret q0) (.ret (L (-2), 0)) <|
    ite' (eqq s (N_.addc 1)) (.ret (L (-3), 0)) <|
    ite' (eqq s ((N_.smul 2).addc 2)) (.ret (L (-2), 0)) <|
    ite' (andP (geq q N_) (eqq s (N_.addc 2))) (.ret (L (-2), 0)) <|
    ite' (geq q N_) (.ret (n2.sub s2, 0)) <|
    let x := (N_.add q).addc 1
    ite' (eqq s (N_.addc 2))
      ((eqq q (L 1)).bind fun c => .ret (L (-2), if c then 2 else 0)) <|
    ite' (ltq s x) (.ret (n2.sub s2, 0)) <|
    ite' (eqq s x) (.ret ((n2.sub s2).addc (-3), 1)) <|
    ite' (geq (N_.smul 2) s) (.ret ((n2.sub s2).addc (-3), 0)) (.ret (L (-3), 0))
  sel.bind fun mk =>
  let m := mk.1
  (comb m r).bind fun v =>
  if mk.2 = 1 then ite' (eqq r (m.addc 4)) (.ret false) (.ret v)
  else if mk.2 = 2 then ite' (eqq r (n_.addc (-3))) (.ret false) (.ret v)
  else .ret v

/-- T230's Y at relative row i, period parameter b -/
def Y (i J r b : Lin) : Prog Bool :=
  let t := J.sub i
  (geq i n_).bind fun big =>
  let c1 := (N_.add i).addc (if big then -1 else 1)
  let c2 := c1.add N_
  ite' (orP (orP (orP (geq b (L 5)) (andP (eqq b (L 4)) (geq t ((L (-4)).sub N_))))
              (andP (eqq b (L 3)) (geq t (N_.addc (-1)))))
            (andP (eqq b (L 2)) (geq t ((N_.smul 3).addc 2))))
    (ite' (ltq J c1) (phi 1 b t J r) (Fval i J r)) <|
  ite' (orP (geq ((L 2).sub N_) b)
            (andP (eqq b ((L 3).sub N_)) (orP (geq (N_.addc (-1)) t) (.ret big))))
    (ite' (ltq J c2) (phi 2 b t J r) (Fval i J r)) <|
  ite' (ltq J (if big then c1 else c2)) (phi 1 b t J r) (Fval i J r)

/-- fam after the `i < 0` shift -/
def famB (i J r b : Lin) : Prog Bool :=
  ite' (geq b ((L 3).sub N_)) (F1.Fam.EraU240.psi i J r b) <|
  ite' (andP (eqq b ((L 2).sub N_)) (geq (n_.addc (-2)) i))
    (let t := J.sub i
     ite' (eqq t N_) (comb (L (-3)) r) <|
     ite' (eqq t (N_.addc 1)) (Wc (L (-1)) r) (Y i J r b))
    (Y i J r b)

/-- fam: Omega_b; if i < 0 move to the period above (i + h, b + 1) -/
def fam (i J r b : Lin) : Prog Bool :=
  ite' (ltq i (L 0)) (famB (i.add h_) J r (b.addc 1)) (famB i J r b)

/-- cellval: reduce r mod n into [0, n) (shifting J), r2 = 0 gives False -/
def cellval (i J r b : Lin) : Prog Bool :=
  (normmod r n_).bind fun p =>
  ite' (eqq p.1 (L 0)) (.ret false) (fam i (J.addc (-p.2)) p.1 b)

/-- one iteration of rule's loop over s: both cellval tests always run; live accumulates -/
def liveStep (i J r b : Lin) (live : Bool) (s : Lin) : Prog Bool :=
  (ite' (andP (eqq J (L 0)) (ltq r s))
    (cellval ((i.add r).sub s) (L 0) (s.sub r) b)
    (cellval i J (r.sub s) b)).bind fun v1 =>
  (cellval (i.sub s) J (r.add s) b).bind fun v2 => .ret (live || v1 || v2)

/-- end242's `rule(i, J, r, b)` (its `prop`) -/
def ruleB (i J r b : Lin) : Prog Bool :=
  (fam i J r b).bind fun me =>
  (S1.foldl (fun (acc : Prog Bool) (s : Lin) => acc.bind fun live => liveStep i J r b live s) (Prog.ret false)).bind fun live =>
  (andP (geq r (L 1)) (.ret (!live))).bind fun want => .ret (me == want)

/-- inbox: block in the H* box -/
def inbox (i J b : Lin) : Prog Bool :=
  ite' (geq (N_.smul 4) J)
    (ite' (geq b ((L 4).sub N_)) (.ret true) <|
     let t := J.sub i
     ite' (eqq b ((L 3).sub N_)) (geq t ((L (-3)).sub N_)) <|
     ite' (eqq b ((L 2).sub N_)) (geq t N_) (.ret false))
    (.ret false)

/-- cmp's `prop`: Psi_b == Y (both always evaluated), or inbox -/
def cmpB (i J r b : Lin) : Prog Bool :=
  (F1.Fam.EraU240.psi i J r b).bind fun a => (Y i J r b).bind fun y =>
  if a == y then .ret true else inbox i J b

structure Case where
  cls : Cls
  al : Int
  be : Int
  rho : Int
  ga : Int

inductive Mode where
  | zone | right | compare

/-- base_case(cls, al, be, rho, ga): J, r, b, i -/
def JJ (c : Case) : Lin := L c.be (Q := 3)
def rr (c : Case) : Lin := L c.rho (R := 3)
def bb (c : Case) : Lin := L c.ga (B := 3)
def ii (c : Case) : Lin :=
  match c.cls with
  | .REG => L c.al (A := 3)
  | .RN => n_
  | .RS => n_.addc 1

/-- rule for MODE zone / right (same prop) -/
def rule (c : Case) : Prog Bool := ruleB (ii c) (JJ c) (rr c) (bb c)

/-- cmp(...) for MODE compare -/
def ruleC (c : Case) : Prog Bool := cmpB (ii c) (JJ c) (rr c) (bb c)

/-- base_case's constraints in the given MODE -/
def consG (mode : Mode) (c : Case) : List Lin :=
  let Jlo := match mode with
    | .right => (N_.smul 4).addc 4
    | _ => L 0
  let Jhi := match mode with
    | .right => (N_.smul 5).addc 3
    | .compare => (N_.smul 5).addc 4
    | .zone => (N_.smul 4).addc 3
  let blo := match mode with
    | .compare => (L 3).sub N_
    | _ => N_.smul (-2)
  let bhi := match mode with
    | .compare => N_.addc 1
    | _ => (L 2).sub N_
  [L (-1) (M := 1), (JJ c).sub Jlo, Jhi.sub (JJ c), rr c, (n_.addc (-1)).sub (rr c),
   (bb c).sub blo, bhi.sub (bb c)] ++
  (match c.cls with
   | .REG => [ii c, (n_.addc (-1)).sub (ii c)]
   | _ => [L 0 (A := 1), L 0 (A := -1)])

def cons (c : Case) : List Lin := consG .zone c
def consR (c : Case) : List Lin := consG .right c
def consC (c : Case) : List Lin := consG .compare c

/-- cases() (= eraU240.cases): cls in (REG, RN, RS), alpha in range(3) for REG (else 0), beta, rho, gamma in range(3) -/
def allCases : List Case :=
  [Cls.REG, Cls.RN, Cls.RS].flatMap fun cl =>
  ((match cl with | .REG => [0, 1, 2] | _ => [0]) : List Int).flatMap fun al =>
  [0, 1, 2].flatMap fun be => [0, 1, 2].flatMap fun rho => [0, 1, 2].map fun ga => ⟨cl, al, be, rho, ga⟩

/-- `right` mode: same rule, same cases -/
def allCasesR : List Case := allCases
/-- `compare` mode: same cases -/
def allCasesC : List Case := allCases

end
end F1.Fam.End242
