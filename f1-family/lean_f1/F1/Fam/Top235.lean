/-
T235's (TOP) (m11/t235_corner/top235.py, `all` mode), transcribed query by query.  Hand-written.
Coordinates are bulk44's (M, R, Q, I), with a = i = I.  `all` mode proves the 9 cases rho x th twice: rows 0 <= a <= n
(amax "n") and rows 0 <= a <= n+1 (amax "n+1"); `allCases` lists all 18.  Mutations (MUT) are off in `all` mode.
-/
import F1.Fam.B44
namespace F1.Fam.Top235
noncomputable section
open F1.G
open F1.Fam.B44 (L n_ N_ comb label read S1)

/-- read_top: a read (a - sa, d + sa) with i - sa < 0 is a row a - s < 0 and reads 0 -/
def readTop (r i w sa sd : Lin) : Prog Bool :=
  ite' (geP ((L (-1)).sub (i.sub sa))) (.ret false) (read .F r i w sa sd)

/-- top235's `rule(base)`; note the order: me, then live, then the test r >= 1 -/
def ruleT (r i w : Lin) : Prog Bool :=
  (label .F i w).bind fun l => (comb l r).bind fun me =>
  (orP (anyP (S1.map fun s => read .F r i w (L 0) (s.smul (-1))))
       (anyP (S1.map fun s => readTop r i w s s))).bind fun live =>
  (andP (geP (r.addc (-1))) (notP (.ret live))).bind fun want =>
  .ret (me == want)

structure Case where
  rho : Int
  th : Int
  /-- false: amax "n" (rows 0..n); true: amax "n+1" -/
  amax1 : Bool

def rr (c : Case) : Lin := L c.rho (R := 3)
def ww (c : Case) : Lin := L c.th (Q := 3)
def ii (_ : Case) : Lin := L 0 (I := 1)
def topL (c : Case) : Lin := if c.amax1 then n_.addc 1 else n_

def rule (c : Case) : Prog Bool := ruleT (rr c) (ii c) (ww c)

def cons (c : Case) : List Lin :=
  [L (-1) (M := 1), rr c, (n_.sub (L 1)).sub (rr c), ww c, (N_.sub (L 1)).sub (ww c), ii c, (topL c).sub (ii c)]

/-- run_all("n") then run_all("n+1"), each over rho in range(3), th in range(3) -/
def allCases : List Case :=
  [false, true].flatMap fun am => [0, 1, 2].flatMap fun rho => [0, 1, 2].map fun th => ⟨rho, th, am⟩

end
end F1.Fam.Top235
