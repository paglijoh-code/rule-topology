/-
Reflective checker, part 3: soundness.  Hand-written.  Core Lean only.
`checkTree_sound`: if `checkTree a J r H T = true` (checked by the kernel for the data of each case), then
`ruleB (5 + 6M) a J r` holds at every integer point of H.
-/
import F1.Reflect.Sym
import F1.Defs
namespace F1.R
open Lin

-- the elaborator never unfolds the evaluator by itself (the kernel does; `unfold` still works)
attribute [local irreducible] iteM andM orM notM leM ltM eqM mod3M nmodS combS FbS GcS GS frontS topS psiS cellS rdSS
  rdUS liveS ruleS

/-! ### Ok-predicates -/
def OkB (m : M Bool) (X : Bool) : Prop := Ok (fun b => b = X) m
def OkL (v : Env) (m : M Lin) (X : Int) : Prop := Ok (fun l => l.eval v = X) m
def OkI (m : M Int) (X : Int) : Prop := Ok (fun y => y = X) m
def OkC (m : M Bool) (p : Prop) : Prop := Ok (fun b => (p ↔ b = true)) m

theorem ok_mono {α} {P Q : α → Prop} {m : M α} (h : Ok P m) (hpq : ∀ x, P x → Q x) : Ok Q m :=
  fun s x s' e => hpq x (h s x s' e)

theorem ok_iteM {α} {P : α → Prop} {c : M Bool} {p : Prop} {t e : M α} (hc : OkC c p)
    (ht : p → Ok P t) (he : ¬p → Ok P e) : Ok P (iteM c t e) := by
  unfold iteM
  refine ok_bind hc (fun b hb => ?_)
  cases b
  · exact he (fun h => absurd (hb.1 h) (by decide))
  · exact ht (hb.2 rfl)

theorem okB_ite {p : Prop} {inst : Decidable p} {c : M Bool} {t e : M Bool} {X Y : Bool} (hc : OkC c p)
    (ht : OkB t X) (he : OkB e Y) : OkB (iteM c t e) (@ite _ p inst X Y) :=
  ok_iteM hc (fun h => by rw [if_pos h]; exact ht) (fun h => by rw [if_neg h]; exact he)

theorem okL_ite {v : Env} {p : Prop} {inst : Decidable p} {c : M Bool} {t e : M Lin} {X Y : Int} (hc : OkC c p)
    (ht : OkL v t X) (he : OkL v e Y) : OkL v (iteM c t e) (@ite _ p inst X Y) :=
  ok_iteM hc (fun h => by rw [if_pos h]; exact ht) (fun h => by rw [if_neg h]; exact he)

theorem okI_ite {p : Prop} {inst : Decidable p} {c : M Bool} {t e : M Int} {X Y : Int} (hc : OkC c p)
    (ht : OkI t X) (he : OkI e Y) : OkI (iteM c t e) (@ite _ p inst X Y) :=
  ok_iteM hc (fun h => by rw [if_pos h]; exact ht) (fun h => by rw [if_neg h]; exact he)

theorem okB_pure (X : Bool) : OkB (M.pure X) X := ok_pure rfl
theorem okI_pure (X : Int) : OkI (M.pure X) X := ok_pure rfl
theorem okL_pure {v : Env} {l : Lin} {X : Int} (h : l.eval v = X) : OkL v (M.pure l) X := ok_pure h

theorem okC_and {c1 c2 : M Bool} {p q : Prop} (h1 : OkC c1 p) (h2 : OkC c2 q) : OkC (andM c1 c2) (p ∧ q) := by
  unfold andM
  refine ok_iteM h1 (fun hp => ok_mono h2 (fun b hb => ?_)) (fun hp => ok_pure ?_)
  · exact ⟨fun h => hb.1 h.2, fun h => ⟨hp, hb.2 h⟩⟩
  · exact ⟨fun h => absurd h.1 hp, fun h => absurd h (by decide)⟩

theorem okB_or {c1 c2 : M Bool} {X Y : Bool} (h1 : OkB c1 X) (h2 : OkB c2 Y) : OkB (orM c1 c2) (X || Y) := by
  unfold orM
  refine ok_iteM (p := X = true) (ok_mono h1 (fun b hb => by rw [hb])) (fun hp => ok_pure ?_) (fun hp => ok_mono h2 ?_)
  · rw [hp]; rfl
  · intro b hb; rw [hb]; cases X
    · rfl
    · exact absurd rfl hp

theorem okB_not {c : M Bool} {X : Bool} (h : OkB c X) : OkB (notM c) (!X) := by
  unfold notM
  exact ok_bind h (fun b hb => ok_pure (by rw [hb]))

theorem okB_bindL {v : Env} {m : M Lin} {f : Lin → M Bool} {X : Int} {Z : Bool} (hm : OkL v m X)
    (hf : ∀ y, y.eval v = X → OkB (f y) Z) : OkB (M.bind m f) Z := ok_bind hm hf

theorem okL_bindI {v : Env} {m : M Int} {f : Int → M Lin} {X Z : Int} (hm : OkI m X)
    (hf : ∀ y, y = X → OkL v (f y) Z) : OkL v (M.bind m f) Z := ok_bind hm hf

theorem okB_bindL' {v : Env} {m : M Lin} {f : Lin → M Bool} {X : Int} {Z : Bool} (hm : OkL v m X)
    (hf : ∀ y, y.eval v = X → OkB (f y) Z) : OkB (M.bind m f) Z := ok_bind hm hf

theorem eval_nl (v : Env) : nl.eval v = 5 + 6 * v.M := by simp only [nl, Lin.eval]; omega
theorem eval_bl (v : Env) : bl.eval v = 2 + 3 * v.M := by simp only [bl, Lin.eval]; omega

/-- side goals: equalities of evaluated linear forms -/
macro "sev" : tactic => `(tactic| ((try simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_smul, Lin.eval_addc,
  Lin.eval_const, Lin.eval_neg1, eval_nl, eval_bl, NN] at *) <;> omega))

section
variable {H : List Lin} {v : Env} (hv : Sat H v)
include hv

theorem okC_le (x y : Lin) {X Y : Int} (hx : x.eval v = X) (hy : y.eval v = Y) : OkC (leM H x y) (X ≤ Y) := by
  unfold leM; exact ok_mono (ok_dec H v hv _) (fun b hb => by
    rw [eval_sub, hx, hy] at hb; exact ⟨fun h => hb.1 (by omega), fun h => by have := hb.2 h; omega⟩)

theorem okC_lt (x y : Lin) {X Y : Int} (hx : x.eval v = X) (hy : y.eval v = Y) : OkC (ltM H x y) (X < Y) := by
  unfold ltM; exact ok_mono (ok_dec H v hv _) (fun b hb => by
    rw [eval_addc, eval_sub, hx, hy] at hb; exact ⟨fun h => hb.1 (by omega), fun h => by have := hb.2 h; omega⟩)

theorem okC_eq (x y : Lin) {X Y : Int} (hx : x.eval v = X) (hy : y.eval v = Y) : OkC (eqM H x y) (X = Y) := by
  unfold eqM; exact ok_mono (okC_and (okC_le hv x y hx hy) (okC_le hv y x hy hx))
    (fun b hb => ⟨fun h => hb.1 ⟨by omega, by omega⟩, fun h => by have := hb.2 h; omega⟩)

end

theorem okC_mod3 {v : Env} (x : Lin) {X : Int} (k : Int) (hx : x.eval v = X) : OkC (mod3M x k) (X % 3 = k) := by
  intro s b s' e
  simp only [mod3M] at e
  split at e
  · rename_i hd
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1, decide_eq_true_iff, ← hx]
    simp only [div3, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    obtain ⟨k1, e1⟩ := Int.dvd_of_emod_eq_zero h1
    obtain ⟨k2, e2⟩ := Int.dvd_of_emod_eq_zero h2
    obtain ⟨k3, e3⟩ := Int.dvd_of_emod_eq_zero h3
    obtain ⟨k4, e4⟩ := Int.dvd_of_emod_eq_zero h4
    simp only [Lin.eval, e1, e2, e3, e4, Int.mul_assoc]
    generalize k1 * v.M = t1; generalize k2 * v.A = t2; generalize k3 * v.Q = t3; generalize k4 * v.R = t4
    omega
  · cases e

/-- one step of the automatic proof of the evaluator lemmas -/
syntax "okstep" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| okstep) => `(tactic| first
      | apply okB_ite | apply okL_ite | apply okI_ite | apply okC_and
      | apply okC_lt hv | apply okC_le hv | apply okC_eq hv | apply okC_mod3 (v := v)
      | apply okB_pure | apply okI_pure | apply okL_pure | apply okB_or | apply okB_not)
macro "okauto" : tactic => `(tactic| repeat (first | sev | okstep))

section
variable {H : List Lin} {v : Env} (hv : Sat H v)
include hv

theorem ok_nmod (x b : Lin) {X Bv : Int} (hx : x.eval v = X) (hb : b.eval v = Bv) :
    OkL v (nmodS H x b) (nmod X Bv) := by
  unfold nmodS nmod; okauto

theorem ok_comb (m r : Lin) {Mv Rv : Int} (hm : m.eval v = Mv) (hr : r.eval v = Rv) :
    OkB (combS H m r) (comb Mv Rv) := by
  unfold combS comb; okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_comb hv)

theorem ok_Fb (i J r : Lin) {I Jv Rv : Int} (hi : i.eval v = I) (hJ : J.eval v = Jv) (hr : r.eval v = Rv) :
    OkB (FbS H i J r) (Fb (5 + 6 * v.M) I Jv Rv) := by
  unfold FbS Fb
  refine okB_ite (okC_lt hv _ _ hi (eval_nl v))
    (okB_bindL (X := nmod (Jv - I - 1) (NN (5 + 6 * v.M))) (ok_nmod hv _ _ (by sev) (by sev)) (fun y hy => ?_)) ?_
  · okauto
  refine okB_ite (okC_eq hv _ _ hi (eval_nl v))
    (okB_bindL (X := nmod Jv (NN (5 + 6 * v.M))) (ok_nmod hv _ _ (by sev) (by sev)) (fun y hy => ?_))
    (okB_bindL (X := nmod (Jv - 1) (NN (5 + 6 * v.M))) (ok_nmod hv _ _ (by sev) (by sev)) (fun y hy => ?_))
  · okauto
  · okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_Fb hv)

theorem ok_G (a : Lin) {A : Int} (ha : a.eval v = A) : OkL v (GS H a) (G (5 + 6 * v.M) A) := by
  unfold GS G
  refine okL_ite (okC_eq hv _ _ ha (eval_nl v)) (okL_pure (by sev)) ?_
  refine okL_bindI (X := if A % 3 = 0 then -1 else if A % 3 = 1 then -2 else 0) ?_ (fun y hy => okL_pure (by sev))
  unfold GcS; okauto

theorem ok_front (a : Lin) {A : Int} (ha : a.eval v = A) : OkL v (frontS H a) (front (5 + 6 * v.M) A) := by
  unfold frontS front; okauto

theorem ok_top (a J r : Lin) {A Jv Rv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv) :
    OkB (topS H a J r) (top (5 + 6 * v.M) A Jv Rv) := by
  unfold topS top
  refine okB_bindL (X := front (5 + 6 * v.M) A) (ok_front hv a ha) (fun f hf => ?_)
  refine okB_ite (okC_le hv _ _ hf hJ) (ok_Fb hv _ _ _ ha hJ hr) ?_
  refine okB_bindL (X := G (5 + 6 * v.M) A) (ok_G hv a ha) (fun g hg => ?_)
  okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_top hv)

theorem ok_psi (a J r : Lin) {A Jv Rv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv) :
    OkB (psiS H a J r) (psiB (5 + 6 * v.M) A Jv Rv) := by
  unfold psiS psiB; okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_psi hv)

theorem ok_cell (a J r : Lin) {A Jv Rv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv) :
    OkB (cellS H a J r) (cell (5 + 6 * v.M) A Jv Rv) := by
  unfold cellS cell; okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_cell hv)

theorem ok_rdS (a J r s : Lin) {A Jv Rv Sv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv)
    (hs : s.eval v = Sv) : OkB (rdSS H a J r s) (rdS (5 + 6 * v.M) A Jv Rv Sv) := by
  unfold rdSS rdS; okauto

theorem ok_rdU (a J r s : Lin) {A Jv Rv Sv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv)
    (hs : s.eval v = Sv) : OkB (rdUS H a J r s) (rdU (5 + 6 * v.M) A Jv Rv Sv) := by
  unfold rdUS rdU; okauto

set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_rdS hv)
set_option hygiene false in
macro_rules | `(tactic| okstep) => `(tactic| apply ok_rdU hv)

theorem ok_live (a J r : Lin) {A Jv Rv : Int} (ha : a.eval v = A) (hJ : J.eval v = Jv) (hr : r.eval v = Rv) :
    OkB (liveS H a J r) (liveB (5 + 6 * v.M) A Jv Rv) := by
  unfold liveS liveB; okauto

theorem ok_rule (a J r : Lin) :
    Ok (fun b => b = true → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v)) (ruleS H a J r) := by
  unfold ruleS
  refine ok_bind (ok_psi hv a J r rfl rfl rfl) (fun p hp => ?_)
  have hq : OkB (iteM (leM H (const 1) r) (notM (liveS H a J r)) (M.pure false))
      (if 1 ≤ r.eval v then !liveB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v) else false) :=
    okB_ite (okC_le hv _ _ (eval_const 1 v) rfl) (okB_not (ok_live hv a J r rfl rfl rfl)) (okB_pure false)
  refine ok_bind hq (fun q hq' => ok_pure (fun h => ?_))
  unfold ruleB
  rw [← hp, ← hq']
  exact beq_iff_eq.mp h

end

/-! ### Leaves and trees -/

theorem pre_sound (v : Env) : ∀ (H : List Lin) (c s : Nat) (H' : List Lin) (s' : Nat),
    pre H c s = some (H', s') → Sat H v → Sat H' v
  | H, 0, s, H', s', e, hv => by
    simp only [pre, Option.some.injEq, Prod.mk.injEq] at e; rw [← e.1]; exact hv
  | H, c + 1, s, H', s', e, hv => by
    simp only [pre] at e
    split at e
    · rename_i hc
      refine pre_sound v _ c _ H' s' e ?_
      intro l hl
      cases hl with
      | head => exact certOK_sound _ _ _ v (readCert_nonneg H v hv _) hc
      | tail _ h => exact hv l h
    · cases e

theorem leaf_sound (a J r : Lin) (H : List Lin) (d : Nat) (h : leafOK a J r H d = true) (v : Env) (hv : Sat H v) :
    ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v) := by
  unfold leafOK at h
  split at h
  · cases h
  · rename_i H' s e
    have hv' := pre_sound v H _ _ H' s e hv
    split at h
    · split at h
      · rename_i s1 e1
        exact ok_rule hv' a J r _ _ _ e1 rfl
      · cases h
    · exfalso
      have := certOK_sound _ _ _ v (readCert_nonneg H' v hv' _) h
      rw [eval_const] at this
      omega

theorem checkTree_sound (a J r : Lin) : ∀ (H : List Lin) (T : Tree), checkTree a J r H T = true →
    ∀ v : Env, Sat H v → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v)
  | H, .leaf d, h, v, hv => leaf_sound a J r H d h v hv
  | H, .split L t f, h, v, hv => by
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hL : 0 ≤ L.eval v
    · exact checkTree_sound a J r _ t h.1 v (fun l hl => by
        cases hl with
        | head => exact hL
        | tail _ h' => exact hv l h')
    · exact checkTree_sound a J r _ f h.2 v (fun l hl => by
        cases hl with
        | head => rw [eval_neg1]; omega
        | tail _ h' => exact hv l h')

theorem sat_nil (v : Env) : Sat [] v := fun _ h => nomatch h
theorem sat_cons {v : Env} {l : Lin} {H : List Lin} (h : 0 ≤ l.eval v) (hH : Sat H v) : Sat (l :: H) v :=
  fun l' hl => by
    cases hl with
    | head => exact h
    | tail _ h' => exact hH l' h'

/-- coverage of one split, for case trees cut into several kernel checks -/
theorem split_sound (a J r L : Lin) {H : List Lin}
    (ht : ∀ v : Env, Sat (L :: H) v → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v))
    (hf : ∀ v : Env, Sat (L.neg1 :: H) v → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v)) :
    ∀ v : Env, Sat H v → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v) := fun v hv => by
  by_cases hL : 0 ≤ L.eval v
  · exact ht v (sat_cons hL hv)
  · exact hf v (sat_cons (by rw [eval_neg1]; omega) hv)

/-- the form used by the generated case theorems -/
theorem case_of_sound (a J r : Lin) (H : List Lin)
    (hs : ∀ v : Env, Sat H v → ruleB (5 + 6 * v.M) (a.eval v) (J.eval v) (r.eval v))
    (M A Q R av Jv rv : Int) (ha : a.eval ⟨M, A, Q, R⟩ = av) (hJ : J.eval ⟨M, A, Q, R⟩ = Jv)
    (hr : r.eval ⟨M, A, Q, R⟩ = rv) (hv : Sat H ⟨M, A, Q, R⟩) : ruleB (5 + 6 * M) av Jv rv := by
  have := hs ⟨M, A, Q, R⟩ hv
  rw [ha, hJ, hr] at this
  exact this

end F1.R
