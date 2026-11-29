/-
Reflective checker, part 1: linear forms over the unknowns (M, A, Q, R), Farkas certificates, and the certificate stream.
Hand-written.  Core Lean only.  Nothing here is trusted: every certificate is checked by `certOK`, proved sound below.

A certificate for `0 ≤ L` from hypotheses H (all `0 ≤ h`) is (k, lam): with cmb = sum lam_i H[i] (lam_i : Nat),
(k+1) L - cmb is a constant mu >= -k; then (k+1) L >= -k, so L > -1, so L >= 0 (L is integer valued).
Certificates are read from one natural number (the stream), digit by digit in base B = 2^16.
-/
namespace F1.R

structure Lin where
  c : Int
  m : Int
  a : Int
  q : Int
  r : Int

structure Env where
  M : Int
  A : Int
  Q : Int
  R : Int

namespace Lin
def eval (l : Lin) (v : Env) : Int := l.c + l.m * v.M + l.a * v.A + l.q * v.Q + l.r * v.R
-- the operations use Int.add / Int.mul / Int.neg directly (no instance unfolding in the kernel)
def add (x y : Lin) : Lin := ⟨Int.add x.c y.c, Int.add x.m y.m, Int.add x.a y.a, Int.add x.q y.q, Int.add x.r y.r⟩
def sub (x y : Lin) : Lin :=
  ⟨Int.add x.c (Int.neg y.c), Int.add x.m (Int.neg y.m), Int.add x.a (Int.neg y.a), Int.add x.q (Int.neg y.q),
   Int.add x.r (Int.neg y.r)⟩
def smul (k : Int) (x : Lin) : Lin := ⟨Int.mul k x.c, Int.mul k x.m, Int.mul k x.a, Int.mul k x.q, Int.mul k x.r⟩
def addc (x : Lin) (k : Int) : Lin := ⟨Int.add x.c k, x.m, x.a, x.q, x.r⟩
def const (k : Int) : Lin := ⟨k, 0, 0, 0, 0⟩
/-- the negation of `0 ≤ x` on integers: `0 ≤ -x - 1` -/
def neg1 (x : Lin) : Lin := ⟨Int.subNatNat 0 (Nat.succ 0) |>.add (Int.neg x.c), Int.neg x.m, Int.neg x.a, Int.neg x.q, Int.neg x.r⟩
/-- x = 0, by a match (cheap in the kernel) -/
def isZ : Int → Bool
  | .ofNat 0 => true
  | _ => false
/-- 0 ≤ x, by a match -/
def isNN : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false
def isConst (x : Lin) : Bool := isZ x.m && isZ x.a && isZ x.q && isZ x.r

theorem iadd (a b : Int) : Int.add a b = a + b := rfl
theorem imul (a b : Int) : Int.mul a b = a * b := rfl
theorem ineg (a : Int) : Int.neg a = -a := rfl
theorem im1 : Int.subNatNat 0 (Nat.succ 0) = -1 := rfl

theorem eval_add (x y : Lin) (v : Env) : (x.add y).eval v = x.eval v + y.eval v := by
  simp only [eval, add, iadd, Int.add_mul]; omega
theorem eval_sub (x y : Lin) (v : Env) : (x.sub y).eval v = x.eval v - y.eval v := by
  simp only [eval, sub, iadd, ineg, Int.add_mul, Int.neg_mul]; omega
theorem eval_smul (k : Int) (x : Lin) (v : Env) : (x.smul k).eval v = k * x.eval v := by
  simp only [eval, smul, imul, Int.mul_add, Int.mul_assoc]
theorem eval_addc (x : Lin) (k : Int) (v : Env) : (x.addc k).eval v = x.eval v + k := by
  simp only [eval, addc, iadd]; omega
theorem eval_const (k : Int) (v : Env) : (const k).eval v = k := by
  simp only [eval, const, Int.zero_mul, Int.add_zero]
theorem eval_neg1 (x : Lin) (v : Env) : x.neg1.eval v = -x.eval v - 1 := by
  simp only [eval, neg1, ineg, im1, Int.add_def, Int.neg_mul]; omega
theorem isZ_eq {x : Int} (h : isZ x = true) : x = 0 := by
  match x, h with
  | .ofNat 0, _ => rfl
theorem isNN_iff (x : Int) : isNN x = true ↔ 0 ≤ x := by
  cases x with
  | ofNat n => simp only [isNN, true_iff]; exact Int.natCast_nonneg n
  | negSucc n =>
    constructor
    · intro h; exact absurd h (by simp [isNN])
    · intro h; exact absurd h (Int.not_le.mpr (Int.negSucc_lt_zero n))
theorem eval_isConst (x : Lin) (v : Env) (h : x.isConst = true) : x.eval v = x.c := by
  simp only [isConst, Bool.and_eq_true] at h
  have h1 := isZ_eq h.1.1.1; have h2 := isZ_eq h.1.1.2; have h3 := isZ_eq h.1.2; have h4 := isZ_eq h.2
  simp only [eval, h1, h2, h3, h4, Int.zero_mul, Int.add_zero]
end Lin

/-- all hypotheses hold at v -/
def Sat (H : List Lin) (v : Env) : Prop := ∀ l ∈ H, 0 ≤ l.eval v

/-- the i-th hypothesis, or 0 -/
def nth : List Lin → Nat → Lin
  | [], _ => Lin.const 0
  | l :: _, 0 => l
  | _ :: t, i + 1 => nth t i

theorem nth_nonneg (v : Env) : ∀ (H : List Lin) (i : Nat), Sat H v → 0 ≤ (nth H i).eval v
  | [], _, _ => by simp [nth, Lin.eval_const]
  | l :: _, 0, h => h l (List.mem_cons_self ..)
  | _ :: t, i + 1, h => nth_nonneg v t i (fun l hl => h l (List.mem_cons_of_mem _ hl))

def B : Nat := 65536

/-- read cnt pairs (index, coefficient) and return sum coeff * H[index] -/
def readComb (H : List Lin) : Nat → Nat → Lin × Nat
  | 0, s => (Lin.const 0, s)
  | c + 1, s =>
    let p := readComb H c (s / B / B)
    (p.1.add ((nth H (s % B)).smul (Int.ofNat (s / B % B))), p.2)

theorem readComb_nonneg (H : List Lin) (v : Env) (hv : Sat H v) :
    ∀ (c s : Nat), 0 ≤ (readComb H c s).1.eval v
  | 0, s => by simp [readComb, Lin.eval_const]
  | c + 1, s => by
    simp only [readComb, Lin.eval_add, Lin.eval_smul]
    have h1 := readComb_nonneg H v hv c (s / B / B)
    have h2 := nth_nonneg v H (s % B) hv
    have h3 : (0 : Int) ≤ Int.ofNat (s / B % B) := Int.natCast_nonneg _
    have := Int.mul_nonneg h3 h2
    omega

/-- (k, cmb) from the stream -/
def readCert (H : List Lin) (s : Nat) : (Nat × Lin) × Nat :=
  let p := readComb H (s / B % B) (s / B / B)
  ((s % B, p.1), p.2)

theorem readCert_nonneg (H : List Lin) (v : Env) (hv : Sat H v) (s : Nat) :
    0 ≤ (readCert H s).1.2.eval v := readComb_nonneg H v hv _ _

/-- the certificate check: (k+1) L - cmb is a constant >= -k -/
def certOK (L : Lin) (k : Nat) (cmb : Lin) : Bool :=
  let D := (L.smul (Int.ofNat (k + 1))).sub cmb
  D.isConst && Lin.isNN (Int.add D.c (Int.ofNat k))

theorem certOK_sound (L : Lin) (k : Nat) (cmb : Lin) (v : Env) (hc : 0 ≤ cmb.eval v)
    (h : certOK L k cmb = true) : 0 ≤ L.eval v := by
  simp only [certOK, Bool.and_eq_true, Lin.isNN_iff, Lin.iadd] at h
  obtain ⟨h1, h2⟩ := h
  have hk1 : Int.ofNat (k + 1) = (k : Int) + 1 := rfl
  rw [hk1] at h1 h2
  have h2' : -(k : Int) ≤ ((L.smul ((k : Int) + 1)).sub cmb).c := by
    have : Int.ofNat k = (k : Int) := rfl
    omega
  have e := Lin.eval_isConst _ v h1
  rw [Lin.eval_sub, Lin.eval_smul] at e
  have hk : (0 : Int) ≤ k := Int.natCast_nonneg k
  -- (k+1) * L = cmb + D.c >= -k
  have key : -(k : Int) ≤ ((k : Int) + 1) * L.eval v := by omega
  by_cases hL : 0 ≤ L.eval v
  · exact hL
  · exfalso
    have : ((k : Int) + 1) * L.eval v ≤ ((k : Int) + 1) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- a linear form from the stream: five zigzag digits -/
def zig (x : Nat) : Int := if x % 2 = 0 then ((x / 2 : Nat) : Int) else -((x / 2 : Nat) : Int) - 1

def readLin (s : Nat) : Lin × Nat :=
  (⟨zig (s % B), zig (s / B % B), zig (s / B / B % B), zig (s / B / B / B % B), zig (s / B / B / B / B % B)⟩,
   s / B / B / B / B / B)

/-! ### The checking monad: a state (the stream) that can fail -/

def M (α : Type) : Type := Nat → Option (α × Nat)
def M.pure {α} (x : α) : M α := fun s => some (x, s)
def M.bind {α β} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | some (x, s') => f x s'
  | none => none

/-- `Ok P m`: every value m can return satisfies P -/
def Ok {α} (P : α → Prop) (m : M α) : Prop := ∀ s x s', m s = some (x, s') → P x

theorem ok_pure {α} {P : α → Prop} {x : α} (h : P x) : Ok P (M.pure x) := by
  intro s y s' e; simp only [M.pure, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact h

theorem ok_bind {α β} {P : β → Prop} {Q : α → Prop} {m : M α} {f : α → M β} (hm : Ok Q m)
    (hf : ∀ x, Q x → Ok P (f x)) : Ok P (M.bind m f) := by
  intro s y s' e
  simp only [M.bind] at e
  split at e
  · rename_i x s1 h; exact hf x (hm s x s1 h) s1 y s' e
  · cases e

/-- decide 0 ≤ L: constants directly, otherwise by the next certificate of the stream (digit b: 1 = true, else false) -/
def dec (H : List Lin) (L : Lin) : M Bool := fun s =>
  if L.isConst then some (Lin.isNN L.c, s)
  else
    let rc := readCert H (s / B)
    if certOK (if s % B = 1 then L else L.neg1) rc.1.1 rc.1.2 then some (s % B = 1, rc.2) else none

theorem ok_dec (H : List Lin) (v : Env) (hv : Sat H v) (L : Lin) :
    Ok (fun b => (0 ≤ L.eval v ↔ b = true)) (dec H L) := by
  intro s b s' e
  unfold dec at e
  by_cases hc : L.isConst = true
  · rw [if_pos hc] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, Lin.eval_isConst L v hc, Lin.isNN_iff]
  · rw [if_neg hc] at e
    have hn0 := readCert_nonneg H v hv (s / B)
    generalize readCert H (s / B) = rc at e hn0
    dsimp only at e
    by_cases h1 : s % B = 1
    · rw [if_pos h1] at e
      cases hk : certOK L rc.1.1 rc.1.2
      · rw [hk] at e; cases e
      · rw [hk, if_pos rfl] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1, decide_eq_true_iff]
        exact ⟨fun _ => h1, fun _ => certOK_sound _ _ _ v hn0 hk⟩
    · rw [if_neg h1] at e
      cases hk : certOK L.neg1 rc.1.1 rc.1.2
      · rw [hk] at e; cases e
      · rw [hk, if_pos rfl] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        have hn := certOK_sound _ _ _ v hn0 hk
        rw [Lin.eval_neg1] at hn
        rw [← e.1, decide_eq_true_iff]
        constructor
        · intro h; omega
        · intro h; exact absurd h h1

end F1.R
