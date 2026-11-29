/-
Helpers shared by the family transcriptions: Python idioms over `Prog`.  Hand-written.
Each mirrors one lp44-family idiom query by query (the order of `o.ge` calls is part of the meaning checked by the kernel).
-/
import F1.G.Prog
namespace F1.G
noncomputable section
open Prog

/-- Python `mod3(x) == k` (mod3 asserts that the unknown coefficients are multiples of 3; otherwise `fail`) -/
def mod3eq (x : Lin) (k : Int) : Prog Bool := (mod3 x).bind (fun y => .ret (decide (y = k)))

/-- Python `any(...)` over a list of tests, left to right, short-circuit -/
def anyP : List (Prog Bool) → Prog Bool
  | [] => .ret false
  | p :: ps => orP p (anyP ps)

/-- the second loop of lp44 families' `normmod`: `while o.ge(sub(x, addc(base, lo))): x = sub(x, base); k -= 1`;
`fuel` bounds the number of tests (running out = fail) -/
def nmDown (base : Lin) (lo : Int) (fuel : Nat) : Lin → Int → Prog (Lin × Int) :=
  Nat.rec (motive := fun _ => Lin → Int → Prog (Lin × Int)) (fun _ _ => .fail)
    (fun _ ih x k => ite' (geP (x.sub (base.addc lo))) (ih (x.sub base) (k - 1)) (.ret (x, k))) fuel

/-- the first loop: `while o.ge(sub(L(lo - 1), x)): x = add(x, base); k += 1`, then the second loop -/
def nmUp (base : Lin) (lo : Int) (fuel : Nat) : Lin → Int → Prog (Lin × Int) :=
  Nat.rec (motive := fun _ => Lin → Int → Prog (Lin × Int)) (fun _ _ => .fail)
    (fun _ ih x k => ite' (geP ((Lin.const (lo - 1)).sub x)) (ih (x.add base) (k + 1)) (nmDown base lo fuel x k)) fuel

/-- lp44 families' `normmod(o, x, base, lo)`: (x + k base in [lo, lo + base), k); at most 16 steps per loop -/
def normmod (x base : Lin) (lo : Int := 0) : Prog (Lin × Int) := nmUp base lo 17 x 0

end
end F1.G
