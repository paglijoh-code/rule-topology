/-
Uniqueness (RESULT.md section 2, step 3): every read of the cell (a, d) has u = 2a + d smaller by s >= 1
(the reflected read too) and stays in the rows <= a, so the rule on the rows <= A determines the table there.
Hand-written; generic in n >= 1 and in the tables.
-/
import F1.Defs
namespace F1

theorem unique_aux (n A : Int) (hn : 1 ≤ n) (T1 T2 : Int → Int → Bool)
    (h1 : TrueTableUpTo n A T1) (h2 : TrueTableUpTo n A T2) :
    ∀ k : Nat, ∀ a d : Int, a ≤ A → 0 ≤ d → 2 * a + d < (k : Int) → T1 a d = T2 a d := by
  intro k
  induction k with
  | zero =>
    intro a d _ hd hu
    rw [h1.1 a d (by omega), h2.1 a d (by omega)]
  | succ k ih =>
    intro a d ha hd hu
    by_cases hneg : a < 0
    · rw [h1.1 a d hneg, h2.1 a d hneg]
    have key : ∀ s, 1 ≤ s → readS T1 a d s = readS T2 a d s ∧ readU T1 a d s = readU T2 a d s := by
      intro s hs
      constructor
      · unfold readS
        by_cases hsd : s ≤ d
        · rw [ite_eq_left hsd, ite_eq_left hsd]; exact ih a (d - s) ha (by omega) (by omega)
        · rw [ite_eq_right hsd, ite_eq_right hsd]; exact ih (a + d - s) (s - d) (by omega) (by omega) (by omega)
      · unfold readU; exact ih (a - s) (d + s) (by omega) (by omega) (by omega)
    have e1 := h1.2 a d (by omega) ha hd
    have e2 := h2.2 a d (by omega) ha hd
    unfold RuleAt at e1 e2
    rw [e1, e2]
    obtain ⟨k1, k1'⟩ := key 1 (by omega)
    obtain ⟨k2, k2'⟩ := key 2 (by omega)
    obtain ⟨k3, k3'⟩ := key n hn
    obtain ⟨k4, k4'⟩ := key (n + 1) (by omega)
    simp only [moves, List.any, k1, k1', k2, k2', k3, k3', k4, k4']

/-- Any two true tables on the rows <= A agree on the rows <= A (all d >= 0). -/
theorem unique (n A : Int) (hn : 1 ≤ n) (T1 T2 : Int → Int → Bool)
    (h1 : TrueTableUpTo n A T1) (h2 : TrueTableUpTo n A T2) (a d : Int) (ha : a ≤ A) (hd : 0 ≤ d) :
    T1 a d = T2 a d :=
  unique_aux n A hn T1 T2 h1 h2 (2 * a + d + 1).toNat a d ha hd (by omega)

end F1
