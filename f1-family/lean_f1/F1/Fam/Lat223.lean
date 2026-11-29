/-
The parts of T223's lat223.py (m11/t223_lattice/lat223.py) that T228's round228.py (modes band / line / slack) calls:
`content`, `comb`, `cellval` (and `eq`, `le`, `normmod`, which are `eqq`, `leq`, `normmod` of F1/G).  Hand-written.
Mutations (MUT) are off and left out.  lat223 reads the module globals n_, N_, h_ (T245 and round228 rebind them to their own
tuple frames); here they are the explicit argument `F : Fr`, so a caller picks its frame by passing its own n, N, h forms.
lat223's own `rule`, `read`, `cell_prop`, `run_all` (its 5-unknown theorem) are not used by round228 and are not transcribed.
-/
import F1.G.Py
namespace F1.Fam.Lat223
noncomputable section
open F1.G

/-- the module globals n_, N_, h_ of lat223, as a frame argument (n = 6M+5, N = 3M+2, h = 6M+7 in the caller's unknowns) -/
structure Fr where
  n : Lin
  N : Lin
  h : Lin

/-- lat223's SS = [L(1), L(2), n_, addc(n_, 1)] in the frame -/
def Fr.SS (F : Fr) : List Lin := [Lin.const 1, Lin.const 2, F.n, F.n.addc 1]

/-- the block kinds of `content`: "C", "D", "T" -/
inductive Kind where
  | C | D | T

/-- Phi's block content: (kind, m); q, s, J linear forms (s already in [0, h)) -/
def content (F : Fr) (q s J : Lin) : Prog (Kind × Lin) :=
  let n_ := F.n
  let N_ := F.N
  let two_n := n_.smul 2
  ite' (leq s (N_.addc (-1)))
    (let thr := ((N_.addc (-1)).sub s).sub q
     ite' (geP ((J.sub thr).sub (Lin.const 1)))
       (ite' (geP (s.addc (-1))) (.ret (Kind.C, (n_.addc (-2)).sub (s.smul 2))) (.ret (Kind.C, Lin.const (-1))))
       (.ret (Kind.C, (n_.addc (-5)).sub (s.smul 2)))) <|
  ite' (eqq s N_) (.ret (Kind.C, Lin.const (-1))) <|
  ite' (leq q (Lin.const 0))
    (ite' (leq s (N_.smul 2)) (.ret (Kind.C, (two_n.addc (-3)).sub (s.smul 2)))
      (ite' (eqq s ((N_.smul 2).addc 1)) (.ret (Kind.C, Lin.const (-3))) (.ret (Kind.C, Lin.const (-2))))) <|
  ite' (eqq s (N_.addc 1)) (.ret (Kind.C, Lin.const (-3))) <|
  ite' (eqq s ((N_.smul 2).addc 2)) (.ret (Kind.C, Lin.const (-2))) <|
  ite' (geP (q.sub N_))
    (ite' (eqq s (N_.addc 2)) (.ret (Kind.C, Lin.const (-2))) (.ret (Kind.C, two_n.sub (s.smul 2)))) <|
  let x := (N_.addc 1).add q
  ite' (eqq s (N_.addc 2))
    (ite' (eqq q (Lin.const 1)) (.ret (Kind.T, Lin.const (-2))) (.ret (Kind.C, Lin.const (-2)))) <|
  ite' (geP ((x.sub s).sub (Lin.const 1))) (.ret (Kind.C, two_n.sub (s.smul 2))) <|
  ite' (eqq s x) (.ret (Kind.D, (two_n.addc (-3)).sub (s.smul 2))) <|
  ite' (leq s (N_.smul 2)) (.ret (Kind.C, (two_n.addc (-3)).sub (s.smul 2))) (.ret (Kind.C, Lin.const (-3)))

/-- the comb C(m) (gap 4) at residue r -/
def comb (m r : Lin) : Prog Bool :=
  ite' (geP (r.addc (-1)))
    (ite' (andP (mod3eq (r.sub m) 0) (geP (m.sub r))) (.ret true)
      (andP (mod3eq ((r.sub m).sub (Lin.const 1)) 0) (geP (r.sub (m.addc 4)))))
    (.ret false)

/-- Phi's value at the cell (q, s, J, r) -/
def cellval (F : Fr) (q s J r : Lin) : Prog Bool :=
  (content F q s J).bind fun km =>
  ite' (comb km.2 r)
    (ite' (match km.1 with | Kind.D => eqq r (km.2.addc 4) | _ => .ret false) (.ret false) <|
     ite' (match km.1 with | Kind.T => eqq r (F.n.addc (-3)) | _ => .ret false) (.ret false) (.ret true))
    (.ret false)

end
end F1.Fam.Lat223
