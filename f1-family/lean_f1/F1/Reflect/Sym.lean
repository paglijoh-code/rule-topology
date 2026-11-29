/-
Reflective checker, part 2: the symbolic evaluator.  Hand-written.  Core Lean only.
Each function mirrors the definition of the same name in F1/Defs.lean, on linear forms in (M, A, Q, R) with n = 5 + 6M:
every comparison is decided by `dec` (a constant, or the next certificate of the stream).
The order of comparisons is the order of gen/gen235r.py (class Ev), which writes the stream.
-/
import F1.Reflect.Lin
namespace F1.R

def iteM {α} (c : M Bool) (t e : M α) : M α := M.bind c (fun b => cond b t e)
def andM (c1 c2 : M Bool) : M Bool := iteM c1 c2 (M.pure false)
def orM (c1 c2 : M Bool) : M Bool := iteM c1 (M.pure true) c2
def notM (c : M Bool) : M Bool := M.bind c (fun b => M.pure (!b))

/-- n = 5 + 6M -/
def nl : Lin := ⟨5, 6, 0, 0, 0⟩
/-- NN n = 2 + 3M -/
def bl : Lin := ⟨2, 3, 0, 0, 0⟩

/-- all variable coefficients divisible by 3 -/
def div3 (x : Lin) : Bool := x.m % 3 == 0 && x.a % 3 == 0 && x.q % 3 == 0 && x.r % 3 == 0

section
variable (H : List Lin)

def leM (x y : Lin) : M Bool := dec H (y.sub x)
def ltM (x y : Lin) : M Bool := dec H ((y.sub x).addc (-1))
def eqM (x y : Lin) : M Bool := andM (leM H x y) (leM H y x)
/-- x % 3 = k, only for x whose residue mod 3 is fixed; otherwise fail -/
def mod3M (x : Lin) (k : Int) : M Bool := fun s => if div3 x then some (decide (x.c % 3 = k), s) else none

def nmodS (x b : Lin) : M Lin :=
  iteM (ltM H x (b.smul (-2))) (M.pure (x.add (b.smul 3))) <|
  iteM (ltM H x (b.smul (-1))) (M.pure (x.add (b.smul 2))) <|
  iteM (ltM H x (Lin.const 0)) (M.pure (x.add b)) <|
  iteM (ltM H x b) (M.pure x) <|
  iteM (ltM H x (b.smul 2)) (M.pure (x.sub (b.smul 1))) <|
  iteM (ltM H x (b.smul 3)) (M.pure (x.sub (b.smul 2))) <|
  iteM (ltM H x (b.smul 4)) (M.pure (x.sub (b.smul 3))) <|
  iteM (ltM H x (b.smul 5)) (M.pure (x.sub (b.smul 4))) <|
  iteM (ltM H x (b.smul 6)) (M.pure (x.sub (b.smul 5))) <|
  M.pure (x.sub (b.smul 6))

def combS (m r : Lin) : M Bool :=
  iteM (ltM H r (Lin.const 1)) (M.pure false) <|
  iteM (andM (mod3M (r.sub m) 0) (leM H r m)) (M.pure true) <|
  iteM (andM (mod3M ((r.sub m).addc (-1)) 0) (leM H (m.addc 4) r)) (M.pure true) (M.pure false)

def FbS (i J r : Lin) : M Bool :=
  iteM (ltM H i nl) (M.bind (nmodS H ((J.sub i).addc (-1)) bl) fun y => combS H ((y.smul 2).addc (-1)) r) <|
  iteM (eqM H i nl) (M.bind (nmodS H J bl) fun y => combS H ((y.smul 2).addc (-2)) r)
    (M.bind (nmodS H (J.addc (-1)) bl) fun y => combS H ((y.smul 2).addc (-2)) r)

def GcS (a : Lin) : M Int := iteM (mod3M a 0) (M.pure (-1)) (iteM (mod3M a 1) (M.pure (-2)) (M.pure 0))

def GS (a : Lin) : M Lin :=
  iteM (eqM H a nl) (M.pure (Lin.const (-3))) (M.bind (GcS a) fun c => M.pure ((nl.sub a).addc c))

def frontS (a : Lin) : M Lin := iteM (ltM H a nl) (M.pure (a.addc 1)) (M.pure (nl.addc (-1)))

def topS (a J r : Lin) : M Bool :=
  M.bind (frontS H a) fun f =>
  iteM (leM H f J) (FbS H a J r) <|
  M.bind (GS H a) fun g =>
  iteM (leM H (g.add (J.smul 2)) (nl.addc (-4))) (combS H (g.add (J.smul 2)) r) <|
  iteM (eqM H (a.sub J) (Lin.const 0)) (combS H (Lin.const (-3)) r) <|
  iteM (mod3M (a.sub J) 1) (combS H (Lin.const (-2)) r) <|
  iteM (mod3M (a.sub J) 2) (combS H (Lin.const (-1)) r) (combS H (nl.addc (-4)) r)

def psiS (a J r : Lin) : M Bool :=
  iteM (ltM H a (Lin.const 0)) (M.pure false) <|
  iteM (leM H ((nl.smul 2).addc 2) a) (M.pure false) <|
  iteM (leM H a nl) (topS H a J r) <|
  iteM (eqM H a (nl.addc 1))
    (iteM (eqM H J (Lin.const 0)) (M.pure false) <|
     iteM (leM H J bl)
       (iteM (eqM H r ((J.smul 2).addc (-1))) (M.pure true) <|
        iteM (andM (eqM H r (nl.addc (-1))) (mod3M J 1)) (M.pure true) (M.pure false)) <|
     iteM (leM H J (nl.addc (-1)))
       (iteM (andM (leM H (Lin.const 1) r) (andM (leM H r ((J.smul 2).sub nl))
                (mod3M (r.sub ((J.smul 2).sub nl)) 0))) (M.pure true) <|
        iteM (andM (leM H (nl.addc (-2)) r) (andM (leM H (((J.smul 2).sub nl).addc 4) r)
                (mod3M ((r.sub ((J.smul 2).sub nl)).addc (-1)) 0))) (M.pure true) (M.pure false))
       (FbS H (nl.addc 1) J r)) <|
  iteM (eqM H J ((a.sub bl).addc (-4)))
    (iteM (eqM H r (nl.addc (-3))) (M.pure false) (combS H (Lin.const (-2)) r)) <|
  iteM (eqM H J ((a.sub bl).addc (-3))) (combS H (Lin.const (-3)) r) <|
  iteM (andM (eqM H a (nl.addc 2)) (andM (mod3M J 1) (andM (leM H (Lin.const 1) J)
          (andM (leM H J (bl.addc (-4))) (eqM H r (nl.addc (-2))))))) (M.pure false) <|
  topS H (a.sub (nl.addc 2)) J r

def cellS (a J r : Lin) : M Bool :=
  iteM (ltM H r (nl.smul (-1)))
    (iteM (eqM H (r.add (nl.smul 2)) (Lin.const 0)) (M.pure false) (psiS H a (J.addc (-2)) (r.add (nl.smul 2)))) <|
  iteM (ltM H r (Lin.const 0))
    (iteM (eqM H (r.add nl) (Lin.const 0)) (M.pure false) (psiS H a (J.addc (-1)) (r.add nl))) <|
  iteM (ltM H r nl)
    (iteM (eqM H r (Lin.const 0)) (M.pure false) (psiS H a J r)) <|
  iteM (ltM H r (nl.smul 2))
    (iteM (eqM H (r.sub nl) (Lin.const 0)) (M.pure false) (psiS H a (J.addc 1) (r.sub nl)))
    (iteM (eqM H (r.sub (nl.smul 2)) (Lin.const 0)) (M.pure false) (psiS H a (J.addc 2) (r.sub (nl.smul 2))))

def rdSS (a J r s : Lin) : M Bool :=
  iteM (andM (eqM H J (Lin.const 0)) (ltM H r s)) (cellS H ((a.add r).sub s) (Lin.const 0) (s.sub r))
    (cellS H a J (r.sub s))

def rdUS (a J r s : Lin) : M Bool := cellS H (a.sub s) J (r.add s)

def liveS (a J r : Lin) : M Bool :=
  orM (orM (orM (orM (orM (orM (orM (rdSS H a J r (Lin.const 1)) (rdUS H a J r (Lin.const 1)))
    (rdSS H a J r (Lin.const 2))) (rdUS H a J r (Lin.const 2)))
    (rdSS H a J r nl)) (rdUS H a J r nl)) (rdSS H a J r (nl.addc 1))) (rdUS H a J r (nl.addc 1))

def ruleS (a J r : Lin) : M Bool :=
  M.bind (psiS H a J r) fun p =>
  M.bind (iteM (leM H (Lin.const 1) r) (notM (liveS H a J r)) (M.pure false)) fun q =>
  M.pure (p == q)

end

/-! ### Leaves and the case tree -/

/-- the preamble: c derived facts, each a linear form and a certificate from the facts so far; prepended to H -/
def pre : List Lin → Nat → Nat → Option (List Lin × Nat)
  | H, 0, s => some (H, s)
  | H, c + 1, s =>
    let p := readLin s
    let rc := readCert H p.2
    if certOK p.1 rc.1.1 rc.1.2 then pre (p.1 :: H) c rc.2 else none

/-- a leaf: digit 0 = preamble length; then the preamble; then 1 = evaluate the rule, else the region is empty
(a certificate for 0 ≤ -1) -/
def leafOK (a J r : Lin) (H : List Lin) (d : Nat) : Bool :=
  match pre H (d % B) (d / B) with
  | none => false
  | some (H', s) =>
    if s % B = 1 then
      (match ruleS H' a J r (s / B) with
       | some (true, _) => true
       | _ => false)
    else certOK (Lin.const (-1)) (readCert H' (s / B)).1.1 (readCert H' (s / B)).1.2

inductive Tree where
  | leaf (d : Nat)
  | split (L : Lin) (t f : Tree)

/-- the case split: at a split on L, the true side adds 0 ≤ L, the false side 0 ≤ -L-1 -/
def checkTree (a J r : Lin) : List Lin → Tree → Bool
  | H, .leaf d => leafOK a J r H d
  | H, .split L t f => checkTree a J r (L :: H) t && checkTree a J r (L.neg1 :: H) f

end F1.R
