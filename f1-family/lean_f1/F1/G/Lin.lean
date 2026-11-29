/-
Generic reflective checker, part 1: linear forms in six unknowns z0..z5 (lp44's (c, z0, ..., z_{NV-1}), NV <= 6, padded with
zeros), Farkas certificates and the certificate stream, and lp44's integer tightening `tightL`.  Hand-written.  Core Lean only.
Nothing here is trusted: every certificate is checked by `certOK`, proved sound below.

A certificate for `0 ≤ L` from hypotheses H (all `0 ≤ h`) is (k, lam): with cmb = sum lam_i H[i] (lam_i : Nat),
(k+1) L - cmb is a constant mu >= -k; then (k+1) L >= -k, so L > -1, so L >= 0 (L is integer valued).
Certificates are read from one natural number (the stream), digit by digit in base B = 2^16.
-/
namespace F1.G

structure Lin where
  c : Int
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int

/-- an integer point (z0, ..., z5) -/
structure Env where
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int

namespace Lin
def eval (l : Lin) (v : Env) : Int :=
  l.c + l.z0 * v.z0 + l.z1 * v.z1 + l.z2 * v.z2 + l.z3 * v.z3 + l.z4 * v.z4 + l.z5 * v.z5
-- the operations use Int.add / Int.mul / Int.neg directly (no instance unfolding in the kernel)
def add (x y : Lin) : Lin :=
  ⟨Int.add x.c y.c, Int.add x.z0 y.z0, Int.add x.z1 y.z1, Int.add x.z2 y.z2, Int.add x.z3 y.z3, Int.add x.z4 y.z4,
   Int.add x.z5 y.z5⟩
def sub (x y : Lin) : Lin :=
  ⟨Int.add x.c (Int.neg y.c), Int.add x.z0 (Int.neg y.z0), Int.add x.z1 (Int.neg y.z1), Int.add x.z2 (Int.neg y.z2),
   Int.add x.z3 (Int.neg y.z3), Int.add x.z4 (Int.neg y.z4), Int.add x.z5 (Int.neg y.z5)⟩
def smul (k : Int) (x : Lin) : Lin :=
  ⟨Int.mul k x.c, Int.mul k x.z0, Int.mul k x.z1, Int.mul k x.z2, Int.mul k x.z3, Int.mul k x.z4, Int.mul k x.z5⟩
def addc (x : Lin) (k : Int) : Lin := ⟨Int.add x.c k, x.z0, x.z1, x.z2, x.z3, x.z4, x.z5⟩
def const (k : Int) : Lin := ⟨k, 0, 0, 0, 0, 0, 0⟩
/-- the negation of `0 ≤ x` on integers: `0 ≤ -x - 1` -/
def neg1 (x : Lin) : Lin :=
  ⟨Int.add (Int.subNatNat 0 (Nat.succ 0)) (Int.neg x.c), Int.neg x.z0, Int.neg x.z1, Int.neg x.z2, Int.neg x.z3,
   Int.neg x.z4, Int.neg x.z5⟩
/-- x = 0, by a match (cheap in the kernel) -/
def isZ : Int → Bool
  | .ofNat 0 => true
  | _ => false
/-- 0 ≤ x, by a match -/
def isNN : Int → Bool
  | .ofNat _ => true
  | .negSucc _ => false
def isConst (x : Lin) : Bool := isZ x.z0 && isZ x.z1 && isZ x.z2 && isZ x.z3 && isZ x.z4 && isZ x.z5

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
  simp only [eval, neg1, ineg, im1, iadd, Int.neg_mul]; omega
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
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  simp only [eval, isZ_eq h0, isZ_eq h1, isZ_eq h2, isZ_eq h3, isZ_eq h4, isZ_eq h5, Int.zero_mul, Int.add_zero]
end Lin

/-- all hypotheses hold at v -/
def Sat (H : List Lin) (v : Env) : Prop := ∀ l ∈ H, 0 ≤ l.eval v

theorem sat_nil (v : Env) : Sat [] v := fun _ h => nomatch h
theorem sat_cons {v : Env} {l : Lin} {H : List Lin} (h : 0 ≤ l.eval v) (hH : Sat H v) : Sat (l :: H) v :=
  fun l' hl => by
    cases hl with
    | head => exact h
    | tail _ h' => exact hH l' h'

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
  have key : -(k : Int) ≤ ((k : Int) + 1) * L.eval v := by omega
  by_cases hL : 0 ≤ L.eval v
  · exact hL
  · exfalso
    have : ((k : Int) + 1) * L.eval v ≤ ((k : Int) + 1) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- a linear form from the stream: seven zigzag digits -/
def zig (x : Nat) : Int := if x % 2 = 0 then ((x / 2 : Nat) : Int) else -((x / 2 : Nat) : Int) - 1

def readLin (s : Nat) : Lin × Nat :=
  (⟨zig (s % B), zig (s / B % B), zig (s / B / B % B), zig (s / B / B / B % B), zig (s / B / B / B / B % B),
    zig (s / B / B / B / B / B % B), zig (s / B / B / B / B / B / B % B)⟩,
   s / B / B / B / B / B / B / B)

/-! ### lp44's integer tightening: divide by the gcd g of the unknown coefficients, floor the constant -/

def gcdL (x : Lin) : Nat :=
  Nat.gcd x.z0.natAbs (Nat.gcd x.z1.natAbs (Nat.gcd x.z2.natAbs (Nat.gcd x.z3.natAbs
    (Nat.gcd x.z4.natAbs x.z5.natAbs))))

/-- lp44.norm: for g = gcd > 1, (c div g, z / g); unchanged otherwise -/
def tightL (x : Lin) : Lin :=
  let g : Int := (gcdL x : Int)
  if 1 < gcdL x then ⟨x.c / g, x.z0 / g, x.z1 / g, x.z2 / g, x.z3 / g, x.z4 / g, x.z5 / g⟩ else x

theorem dvd_natAbs {g : Nat} {z : Int} (h : g ∣ z.natAbs) : (g : Int) ∣ z := Int.ofNat_dvd_left.mpr h

theorem tightL_sound (x : Lin) (v : Env) (h : 0 ≤ x.eval v) : 0 ≤ (tightL x).eval v := by
  unfold tightL
  by_cases hg : 1 < gcdL x
  · rw [if_pos hg]
    generalize hG : gcdL x = G at hg
    have d0 : (G : Int) ∣ x.z0 := dvd_natAbs (hG ▸ Nat.gcd_dvd_left _ _)
    have d1 : (G : Int) ∣ x.z1 := dvd_natAbs (hG ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have d2 : (G : Int) ∣ x.z2 := dvd_natAbs (hG ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    have d3 : (G : Int) ∣ x.z3 := dvd_natAbs (hG ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))))
    have d4 : (G : Int) ∣ x.z4 := dvd_natAbs (hG ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))))
    have d5 : (G : Int) ∣ x.z5 := dvd_natAbs (hG ▸ Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))))
    obtain ⟨k0, e0⟩ := d0; obtain ⟨k1, e1⟩ := d1; obtain ⟨k2, e2⟩ := d2
    obtain ⟨k3, e3⟩ := d3; obtain ⟨k4, e4⟩ := d4; obtain ⟨k5, e5⟩ := d5
    have hG0 : (0 : Int) < (G : Int) := by omega
    have hGn : (G : Int) ≠ 0 := by omega
    simp only [Lin.eval] at h ⊢
    rw [e0, e1, e2, e3, e4, e5] at h ⊢
    simp only [Int.mul_ediv_cancel_left _ hGn]
    simp only [Int.mul_assoc] at h
    have hq := Int.mul_ediv_add_emod x.c G
    have hr0 := Int.emod_nonneg x.c hGn
    have hr1 := Int.emod_lt_of_pos x.c hG0
    generalize k0 * v.z0 = a0 at h ⊢
    generalize k1 * v.z1 = a1 at h ⊢
    generalize k2 * v.z2 = a2 at h ⊢
    generalize k3 * v.z3 = a3 at h ⊢
    generalize k4 * v.z4 = a4 at h ⊢
    generalize k5 * v.z5 = a5 at h ⊢
    generalize x.c / (G : Int) = q at hq ⊢
    generalize x.c % (G : Int) = rr at hq hr0 hr1
    by_cases hc : q + a0 + a1 + a2 + a3 + a4 + a5 ≤ -1
    · exfalso
      have hm := Int.mul_le_mul_of_nonneg_left hc (Int.le_of_lt hG0)
      simp only [Int.mul_add, Int.mul_neg, Int.mul_one] at hm
      omega
    · omega
  · rw [if_neg hg]; exact h

theorem sat_tight (H : List Lin) (v : Env) (h : Sat H v) : Sat (H.map tightL) v := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
  exact tightL_sound x v (h x hx)

end F1.G
