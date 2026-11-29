/-
Generic reflective checker, part 2: programs that ask only "is 0 ≤ L?" (lp44's oracle interface `o.ge(L)`).  Hand-written.
`run v p` is the concrete meaning at the integer point v (lp44's `Conc`); `sym H p` answers each question from the
certificate stream (constants directly).  One soundness theorem, `sym_sound`, then leaves, split trees and `checkTree_sound`.
-/
import F1.G.Lin
namespace F1.G
-- definitions by the recursor (cheap in the kernel); nothing here is meant to be compiled
noncomputable section

inductive Prog (α : Type) where
  | ret : α → Prog α
  | ge : Lin → (Bool → Prog α) → Prog α
  | fail : Prog α

namespace Prog

/-- sequencing (by the recursor: cheap in the kernel) -/
def bind {α β : Type} (p : Prog α) (f : α → Prog β) : Prog β :=
  @Prog.rec α (fun _ => Prog β) (fun a => f a) (fun L _ ih => Prog.ge L ih) Prog.fail p

/-- the concrete meaning at v -/
def run {α : Type} (v : Env) (p : Prog α) : Option α :=
  @Prog.rec α (fun _ => Option α) (fun a => some a)
    (fun L _ ih => ih (Lin.isNN (L.eval v))) none p

/-- the decision of one question from the stream: constants directly; otherwise the next certificate,
digit 1 = true (a certificate for 0 ≤ L), else false (a certificate for 0 ≤ -L-1) -/
def dec (H : List Lin) (L : Lin) (s : Nat) : Option (Bool × Nat) :=
  if L.isConst then some (Lin.isNN L.c, s)
  else
    let rc := readCert H (s / B)
    if certOK (if s % B = 1 then L else L.neg1) rc.1.1 rc.1.2 then some (s % B = 1, rc.2) else none

/-- the symbolic run: every question decided by `dec` -/
def sym {α : Type} (H : List Lin) (p : Prog α) : Nat → Option (α × Nat) :=
  @Prog.rec α (fun _ => Nat → Option (α × Nat)) (fun a s => some (a, s))
    (fun L _ ih s =>
      match dec H L s with
      | some (b, s') => ih b s'
      | none => none)
    (fun _ => none) p

theorem dec_sound (H : List Lin) (v : Env) (hv : Sat H v) (L : Lin) (s : Nat) (b : Bool) (s' : Nat)
    (e : dec H L s = some (b, s')) : Lin.isNN (L.eval v) = b := by
  unfold dec at e
  by_cases hc : L.isConst = true
  · rw [if_pos hc] at e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, Lin.eval_isConst L v hc]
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
        rw [← e.1]
        have := certOK_sound _ _ _ v hn0 hk
        rw [(Lin.isNN_iff _).mpr this]; simp [h1]
    · rw [if_neg h1] at e
      cases hk : certOK L.neg1 rc.1.1 rc.1.2
      · rw [hk] at e; cases e
      · rw [hk, if_pos rfl] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        have hn := certOK_sound _ _ _ v hn0 hk
        rw [Lin.eval_neg1] at hn
        rw [← e.1]
        have : Lin.isNN (L.eval v) = false := by
          cases h : Lin.isNN (L.eval v)
          · rfl
          · have := (Lin.isNN_iff _).mp h; omega
        rw [this]; simp [h1]

theorem sym_sound {α : Type} (H : List Lin) (v : Env) (hv : Sat H v) :
    ∀ (p : Prog α) (s : Nat) (x : α) (s' : Nat), sym H p s = some (x, s') → run v p = some x
  | .ret a, s, x, s', e => by
    simp only [sym, run, Option.some.injEq, Prod.mk.injEq] at e ⊢; exact e.1
  | .ge L k, s, x, s', e => by
    simp only [sym, run] at e ⊢
    split at e
    · rename_i b s1 hd
      rw [dec_sound H v hv L s b s1 hd]
      exact sym_sound H v hv (k b) s1 x s' e
    · cases e
  | .fail, s, x, s', e => by simp only [sym] at e; cases e

theorem run_bind {α β : Type} (v : Env) (f : α → Prog β) :
    ∀ (p : Prog α), run v (p.bind f) = (run v p).bind (fun a => run v (f a))
  | .ret a => rfl
  | .ge L k => by
    show run v ((k (Lin.isNN (L.eval v))).bind f) = _
    rw [run_bind v f (k _)]; rfl
  | .fail => rfl

end Prog

/-! ### Combinators, in the shape of the Python code -/
open Prog

/-- `o.ge(L)`: 0 ≤ L? -/
def geP (L : Lin) : Prog Bool := .ge L .ret
/-- lp44's ge(x, y): x ≥ y -/
def geq (x y : Lin) : Prog Bool := geP (x.sub y)
/-- lp44's le(x, y): x ≤ y -/
def leq (x y : Lin) : Prog Bool := geP (y.sub x)
/-- lp44's lt(x, y): x < y -/
def ltq (x y : Lin) : Prog Bool := geP ((y.sub x).addc (-1))
/-- lp44's gt(x, y): x > y -/
def gtq (x y : Lin) : Prog Bool := geP ((x.sub y).addc (-1))
def ite' {α : Type} (c : Prog Bool) (t e : Prog α) : Prog α := c.bind (fun b => cond b t e)
/-- Python `and` (short-circuit) -/
def andP (c1 c2 : Prog Bool) : Prog Bool := ite' c1 c2 (.ret false)
/-- Python `or` (short-circuit) -/
def orP (c1 c2 : Prog Bool) : Prog Bool := ite' c1 (.ret true) c2
def notP (c : Prog Bool) : Prog Bool := c.bind (fun b => .ret (!b))
/-- lp44's eq(x, y) = ge(x, y) and ge(y, x) -/
def eqq (x y : Lin) : Prog Bool := andP (geq x y) (geq y x)
def neq (x y : Lin) : Prog Bool := notP (eqq x y)

/-- all unknown coefficients divisible by 3 -/
def div3 (x : Lin) : Bool :=
  Lin.isZ (Int.emod x.z0 3) && Lin.isZ (Int.emod x.z1 3) && Lin.isZ (Int.emod x.z2 3) && Lin.isZ (Int.emod x.z3 3) &&
  Lin.isZ (Int.emod x.z4 3) && Lin.isZ (Int.emod x.z5 3)
/-- lp44's mod3: the residue of x mod 3, defined only when the unknown coefficients are divisible by 3 (else the
Python assertion fails, here `fail`) -/
def mod3 (x : Lin) : Prog Int := if div3 x then .ret (Int.emod x.c 3) else .fail

theorem div3_eval (x : Lin) (v : Env) (h : div3 x = true) : (x.eval v) % 3 = x.c % 3 := by
  simp only [div3, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have e0 := Lin.isZ_eq h0; have e1 := Lin.isZ_eq h1; have e2 := Lin.isZ_eq h2
  have e3 := Lin.isZ_eq h3; have e4 := Lin.isZ_eq h4; have e5 := Lin.isZ_eq h5
  obtain ⟨k0, f0⟩ := Int.dvd_of_emod_eq_zero e0
  obtain ⟨k1, f1⟩ := Int.dvd_of_emod_eq_zero e1
  obtain ⟨k2, f2⟩ := Int.dvd_of_emod_eq_zero e2
  obtain ⟨k3, f3⟩ := Int.dvd_of_emod_eq_zero e3
  obtain ⟨k4, f4⟩ := Int.dvd_of_emod_eq_zero e4
  obtain ⟨k5, f5⟩ := Int.dvd_of_emod_eq_zero e5
  simp only [Lin.eval, f0, f1, f2, f3, f4, f5, Int.mul_assoc]
  generalize k0 * v.z0 = t0; generalize k1 * v.z1 = t1; generalize k2 * v.z2 = t2
  generalize k3 * v.z3 = t3; generalize k4 * v.z4 = t4; generalize k5 * v.z5 = t5
  omega

/-! ### Leaves and trees -/

/-- the preamble: c derived facts, each a linear form and a certificate from the facts so far; prepended to H -/
def pre : List Lin → Nat → Nat → Option (List Lin × Nat)
  | H, 0, s => some (H, s)
  | H, c + 1, s =>
    let p := readLin s
    let rc := readCert H p.2
    if certOK p.1 rc.1.1 rc.1.2 then pre (p.1 :: H) c rc.2 else none

theorem pre_sound (v : Env) : ∀ (H : List Lin) (c s : Nat) (H' : List Lin) (s' : Nat),
    pre H c s = some (H', s') → Sat H v → Sat H' v
  | H, 0, s, H', s', e, hv => by
    simp only [pre, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact hv
  | H, c + 1, s, H', s', e, hv => by
    simp only [pre] at e
    split at e
    · rename_i hc
      exact pre_sound v _ c _ H' s' e (sat_cons (certOK_sound _ _ _ v (readCert_nonneg H v hv _) hc) hv)
    · cases e

/-- a leaf: digit 0 = preamble length; then the preamble; then 1 = run p symbolically (it must return true),
else the region is empty (a certificate for 0 ≤ -1) -/
def leafOK (p : Prog Bool) (H : List Lin) (d : Nat) : Bool :=
  match pre H (d % B) (d / B) with
  | none => false
  | some (H', s) =>
    if s % B = 1 then
      (match Prog.sym H' p (s / B) with
       | some (true, _) => true
       | _ => false)
    else certOK (Lin.const (-1)) (readCert H' (s / B)).1.1 (readCert H' (s / B)).1.2

theorem leaf_sound (p : Prog Bool) (H : List Lin) (d : Nat) (h : leafOK p H d = true) (v : Env) (hv : Sat H v) :
    run v p = some true := by
  unfold leafOK at h
  split at h
  · cases h
  · rename_i H' s e
    have hv' := pre_sound v H _ _ H' s e hv
    split at h
    · split at h
      · rename_i s1 e1
        exact sym_sound H' v hv' p _ _ _ e1
      · cases h
    · exfalso
      have := certOK_sound _ _ _ v (readCert_nonneg H' v hv' _) h
      rw [Lin.eval_const] at this
      omega

inductive Tree where
  | leaf (d : Nat)
  | split (L : Lin) (t f : Tree)

/-- the case split: at a split on L, the true side adds 0 ≤ L, the false side 0 ≤ -L-1 -/
def checkTree (p : Prog Bool) : List Lin → Tree → Bool
  | H, .leaf d => leafOK p H d
  | H, .split L t f => checkTree p (L :: H) t && checkTree p (L.neg1 :: H) f

/-- what a case proves: every integer point of H makes the program return true -/
def Holds (p : Prog Bool) (H : List Lin) : Prop := ∀ v : Env, Sat H v → run v p = some true

theorem checkTree_sound (p : Prog Bool) : ∀ (H : List Lin) (T : Tree), checkTree p H T = true → Holds p H
  | H, .leaf d, h, v, hv => leaf_sound p H d h v hv
  | H, .split L t f, h, v, hv => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hL : 0 ≤ L.eval v
    · exact checkTree_sound p _ t h.1 v (sat_cons hL hv)
    · exact checkTree_sound p _ f h.2 v (sat_cons (by rw [Lin.eval_neg1]; omega) hv)

/-- one split, for case trees cut into several kernel checks -/
theorem split_sound (p : Prog Bool) (L : Lin) {H : List Lin} (ht : Holds p (L :: H)) (hf : Holds p (L.neg1 :: H)) :
    Holds p H := fun v hv => by
  by_cases hL : 0 ≤ L.eval v
  · exact ht v (sat_cons hL hv)
  · exact hf v (sat_cons (by rw [Lin.eval_neg1]; omega) hv)

/-- lp44.prove tightens the constraints first; a case proved on the tightened list holds on the original -/
theorem holds_of_tight (p : Prog Bool) (H : List Lin) (h : Holds p (H.map tightL)) : Holds p H :=
  fun v hv => h v (sat_tight H v hv)

/-- weakening: extra hypotheses (lp44 drops constant constraints; the generator may drop any) -/
theorem holds_sub (p : Prog Bool) {H H' : List Lin} (hs : ∀ l ∈ H', l ∈ H) (h : Holds p H') : Holds p H :=
  fun v hv => h v (fun l hl => hv l (hs l hl))

/-- for the family theorems: a property of every element of an explicit list -/
theorem forall_mem_nil' {κ : Type} (P : κ → Prop) : ∀ x ∈ ([] : List κ), P x := fun _ h => nomatch h
theorem forall_mem_cons' {κ : Type} {P : κ → Prop} {a : κ} {l : List κ} (h : P a) (t : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun x hx => by
  cases hx with
  | head => exact h
  | tail _ h' => exact t x h'

end
end F1.G
