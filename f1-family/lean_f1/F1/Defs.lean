/-
F1 = ({1,2,n,n+1}, n), n = 6M+5: the true-table rule and the corner closed form Psi of T235
(m11/t235_corner/RESULT.md sections 1-2; reference code psi235.py).  Hand-written.  Core Lean only.

Cells are (a, d), d = n J + r with 0 <= r < n ("block" J, residue r).  Everything is over Int.
-/
namespace F1

/-! ### The true-table rule, cell coordinates (RESULT.md section 2) -/

/-- the move set {1, 2, n, n+1} -/
def moves (n : Int) : List Int := [1, 2, n, n + 1]

/-- the same-row read for the move s: (a, d - s) if d >= s, else the reflection (a + d - s, s - d) -/
def readS (T : Int → Int → Bool) (a d s : Int) : Bool :=
  if s ≤ d then T a (d - s) else T (a + d - s) (s - d)

/-- the upper read for the move s: (a - s, d + s) -/
def readU (T : Int → Int → Bool) (a d s : Int) : Bool := T (a - s) (d + s)

/-- The rule at the cell (a, d): T(a,d) = [n does not divide d] and no read is P. -/
def RuleAt (n : Int) (T : Int → Int → Bool) (a d : Int) : Prop :=
  T a d = (decide (d % n ≠ 0) && !((moves n).any (fun s => readS T a d s || readU T a d s)))

/-- rows a < 0 read 0 -/
def RowsNeg (T : Int → Int → Bool) : Prop := ∀ a d, a < 0 → T a d = false

/-- T is a true table on the rows 0 <= a <= A: rows < 0 read 0, and the rule holds on every cell
(a, d), 0 <= a <= A, d >= 0. -/
def TrueTableUpTo (n A : Int) (T : Int → Int → Bool) : Prop :=
  RowsNeg T ∧ ∀ a d, 0 ≤ a → a ≤ A → 0 ≤ d → RuleAt n T a d

/-! ### Closed forms in block coordinates -/

def NN (n : Int) : Int := (n - 1) / 2

/-- x reduced into [0, b), written as a finite chain of cases; equals x % b for -3b <= x < 7b
(lemma `nmod_eq_emod` in F1.Bridge; the zone uses -2N-3 <= x <= 2n+3 < 5N). -/
def nmod (x b : Int) : Int :=
  if x < -2 * b then x + 3 * b
  else if x < -b then x + 2 * b
  else if x < 0 then x + b
  else if x < b then x
  else if x < 2 * b then x - b
  else if x < 3 * b then x - 2 * b
  else if x < 4 * b then x - 3 * b
  else if x < 5 * b then x - 4 * b
  else if x < 6 * b then x - 5 * b
  else x - 6 * b

/-- C(m): the gap-4 comb (Fform.comb), residues 1..n-1: r = m (mod 3) and r <= m, or r = m+1 (mod 3) and r >= m+4. -/
def comb (m r : Int) : Bool :=
  if r < 1 then false
  else if (r - m) % 3 = 0 ∧ r ≤ m then true
  else if (r - m - 1) % 3 = 0 ∧ m + 4 ≤ r then true
  else false

/-- T32's far field F at a row with i = a mod h (0 <= i <= n+1), block J, residue r (Fform.F):
label 2((J-i-1) mod N) - 1 for i < n, 2(J mod N) - 2 for i = n, 2((J-1) mod N) - 2 for i = n+1. -/
def Fb (n i J r : Int) : Bool :=
  if i < n then comb (2 * nmod (J - i - 1) (NN n) - 1) r
  else if i = n then comb (2 * nmod J (NN n) - 2) r
  else comb (2 * nmod (J - 1) (NN n) - 2) r

/-- G(a) = n - a + c(a mod 3), c = (-1, -2, 0), for a <= n-1;  G(n) = -3 -/
def G (n a : Int) : Int :=
  if a = n then -3
  else n - a + (if a % 3 = 0 then -1 else if a % 3 = 1 then -2 else 0)

/-- f(a) = a + 1 for a <= n-1, f(n) = n - 1 -/
def front (n a : Int) : Int := if a < n then a + 1 else n - 1

/-- Psi on the rows 0 <= a <= n (RESULT.md section 1, "Rows 0 <= a <= n"). -/
def top (n a J r : Int) : Bool :=
  if front n a ≤ J then Fb n a J r
  else if G n a + 2 * J ≤ n - 4 then comb (G n a + 2 * J) r
  else if a - J = 0 then comb (-3) r
  else if (a - J) % 3 = 1 then comb (-2) r
  else if (a - J) % 3 = 2 then comb (-1) r
  else comb (n - 4) r

/-- Psi(a, J, r), 0 <= r < n, rows 0 <= a <= 2n+1 (rows a < 0 read 0; rows a >= 2n+2 are outside the
corner and are set to false: the zone theorem never reads them). -/
def psiB (n a J r : Int) : Bool :=
  if a < 0 then false
  else if 2 * n + 2 ≤ a then false
  else if a ≤ n then top n a J r
  else if a = n + 1 then
    -- the sparse row n+1
    if J = 0 then false
    else if J ≤ NN n then
      (if r = 2 * J - 1 then true else if r = n - 1 ∧ J % 3 = 1 then true else false)
    else if J ≤ n - 1 then
      (if 1 ≤ r ∧ r ≤ 2 * J - n ∧ (r - (2 * J - n)) % 3 = 0 then true
       else if n - 2 ≤ r ∧ 2 * J - n + 4 ≤ r ∧ (r - (2 * J - n) - 1) % 3 = 0 then true
       else false)
    else Fb n (n + 1) J r
  else
    -- rows a = h + a', 0 <= a' <= n-1
    if J = a - NN n - 4 then (if r = n - 3 then false else comb (-2) r)
    else if J = a - NN n - 3 then comb (-3) r
    else if a = n + 2 ∧ J % 3 = 1 ∧ 1 ≤ J ∧ J ≤ NN n - 4 ∧ r = n - 2 then false
    else top n (a - (n + 2)) J r

/-- the cell (a, nJ + r) for a residue r in [-2n, 3n) not yet reduced (reads shift r by +-s);
residue 0 reads 0 -/
def cell (n a J r : Int) : Bool :=
  if r < -n then (if r + 2 * n = 0 then false else psiB n a (J - 2) (r + 2 * n))
  else if r < 0 then (if r + n = 0 then false else psiB n a (J - 1) (r + n))
  else if r < n then (if r = 0 then false else psiB n a J r)
  else if r < 2 * n then (if r - n = 0 then false else psiB n a (J + 1) (r - n))
  else (if r - 2 * n = 0 then false else psiB n a (J + 2) (r - 2 * n))

/-- block form of readS: d = nJ + r < s happens only for J = 0, r < s -/
def rdS (n a J r s : Int) : Bool :=
  if J = 0 ∧ r < s then cell n (a + r - s) 0 (s - r) else cell n a J (r - s)

def rdU (n a J r s : Int) : Bool := cell n (a - s) J (r + s)

def liveB (n a J r : Int) : Bool :=
  rdS n a J r 1 || rdU n a J r 1 || rdS n a J r 2 || rdU n a J r 2 ||
  rdS n a J r n || rdU n a J r n || rdS n a J r (n + 1) || rdU n a J r (n + 1)

/-- the rule for Psi at the cell (a, nJ + r), 0 <= r < n, in block coordinates -/
def ruleB (n a J r : Int) : Prop :=
  psiB n a J r = (if 1 ≤ r then !liveB n a J r else false)

/-! ### The zone (RESULT.md section 2, step 1) -/

/-- Fs(a): f(a) for a <= n, n for a = n+1, a - N - 2 for a >= n+2 -/
def Fs (n a : Int) : Int := if a ≤ n then front n a else if a = n + 1 then n else a - NN n - 2

/-- Z(a) = Fs(a) + 1 for a <= n+1, a for a >= n+2 -/
def Zb (n a : Int) : Int := if a ≤ n + 1 then Fs n a + 1 else a

/-- Psi as a table in cell coordinates -/
def Psi (n : Int) (a d : Int) : Bool := psiB n a (d / n) (d % n)

end F1
