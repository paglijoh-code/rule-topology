/-
T245's YE == YR check (m11/t245_yeq/yeq245.py, `all` mode), transcribed query by query.  Hand-written.
Same unknowns (M, A, Q, R, B) as end242.  `ycmp` compares end242's Y (YE) with round228's evaluators (YR, `ysym`).
Python rebinds round228/lat223's module globals R.n_, R.N_, R.h_ to eraA240's and sets R.LAM = Lam before each call; here
they are explicit arguments: the frame `⟨n_, N_, h_⟩` (B44's, = eraA240's) and `Lam`.  R.L / lat223.L only ever build
constants in the calls made here (Lat223.lean uses Lin.const).  Mutations (MUT) are off and left out; cross / coords /
numpy_cross / mutate are not transcribed.  Python's `assert s == (s0 if k == 1 else s1)` (equality of two linear forms as
tuples) is kept: `linEq` compares the seven coefficients and a mismatch is `.fail`, as the assert would be.
`le_(o, x, y)` = `o.ge(sub(y, x))` = `leq x y` (F1/G's).
-/
import F1.Fam.End242
import F1.Fam.Round228
namespace F1.Fam.Yeq245
noncomputable section
open F1.G
open F1.Fam.B44 (n_ N_ h_)
open F1.Fam.EraA240 (L Fval)
/-- end242's case type (cls, al, be, rho, ga) -/
abbrev Case := F1.Fam.End242.Case

/-- the frame rebinding of round228 / lat223: eraA240's n_, N_, h_ -/
def fr : F1.Fam.Lat223.Fr := ⟨n_, N_, h_⟩

/-- Python tuple equality of two linear forms -/
def linEq (x y : Lin) : Bool :=
  x.c == y.c && x.z0 == y.z0 && x.z1 == y.z1 && x.z2 == y.z2 && x.z3 == y.z3 && x.z4 == y.z4 && x.z5 == y.z5

/-- round228's Y at relative row i, block J, residue r, period parameter b; `none` if k >= 3 -/
def ysym (i J r b : Lin) : Prog (Option Bool) :=
  let t := J.sub i
  (normmod ((L (-2)).sub t) h_).bind fun p0 =>
  let s0 := p0.1
  let q0 := (((N_.smul 3).addc 3).sub b).sub (L p0.2)
  (normmod ((N_.addc (-2)).sub t) h_).bind fun p1 =>
  let s1 := p1.1
  let q1 := ((L 3).sub b).sub (L p1.2)
  (normmod (((N_.smul 2).addc (-2)).sub t) h_).bind fun p2 =>
  let q2 := (((L 3).sub b).sub (N_.smul 4)).sub (L p2.2)
  ite' (leq q0 (L (-2))) ((Fval i J r).bind fun v => .ret (some v)) <|
  let go (q Lam sExp : Lin) : Prog (Option Bool) :=
    let j := (J.sub Lam).sub i
    (normmod ((L (-3)).sub j) h_).bind fun sp =>
    if linEq sp.1 sExp then (F1.Fam.Round228.gam fr Lam q sp.1 J i j r).bind fun v => .ret (some v) else .fail
  ite' (leq q1 (L (-1))) (go q0 (L 1) s0) <|
  ite' (leq q2 (L (-1))) (go q1 (N_.addc 1) s1) (.ret none)

/-- ycmp's `prop`: ysym is not None and end242.Y == it -/
def ycmpB (i J r b : Lin) : Prog Bool :=
  (ysym i J r b).bind fun o =>
  match o with
  | none => .ret false
  | some v => (F1.Fam.End242.Y i J r b).bind fun y => .ret (y == v)

def rule (c : Case) : Prog Bool :=
  ycmpB (F1.Fam.End242.ii c) (F1.Fam.End242.JJ c) (F1.Fam.End242.rr c) (F1.Fam.End242.bb c)

/-- base_case: zone for -2N <= b <= N+1, 0 <= J <= 5N+4 -/
def cons (c : Case) : List Lin :=
  let J := F1.Fam.End242.JJ c
  let r := F1.Fam.End242.rr c
  let b := F1.Fam.End242.bb c
  let i := F1.Fam.End242.ii c
  [L (-1) (M := 1), J, ((N_.smul 5).addc 4).sub J, r, (n_.addc (-1)).sub r, b.sub (N_.smul (-2)), (N_.addc 1).sub b] ++
  (match c.cls with
   | .REG => [i, (n_.addc (-1)).sub i]
   | _ => [L 0 (A := 1), L 0 (A := -1)])

/-- cases() = end242's (eraU240's) enumeration -/
def allCases : List Case := F1.Fam.End242.allCases

end
end F1.Fam.Yeq245
