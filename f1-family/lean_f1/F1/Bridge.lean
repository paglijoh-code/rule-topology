/-
From block coordinates to cell coordinates: the block rule `ruleB n a J r` (what the generated leaves prove)
implies the cell rule `RuleAt n (Psi n) a (nJ + r)` of RESULT.md section 2.  Hand-written, generic in n >= 5.
-/
import F1.Defs
namespace F1

theorem divmod (n q r : Int) (hn : 0 < n) (h0 : 0 ≤ r) (h1 : r < n) :
    (n * q + r) / n = q ∧ (n * q + r) % n = r :=
  (Int.ediv_emod_unique hn).mpr ⟨Int.add_comm _ _, h0, h1⟩

/-- Psi at residue 0 is empty -/
theorem psiB_r0 (n a J : Int) (hn : 5 ≤ n) : psiB n a J 0 = false := by
  unfold psiB top G front Fb nmod NN comb
  simp (config := { maxSteps := 400000 }) (disch := omega) only
    [↓ite_eq_left, ↓ite_eq_right, ite_eq_left, ite_eq_right, ite_self]

theorem Psi_blk (n a q r : Int) (hn : 0 < n) (h0 : 0 ≤ r) (h1 : r < n) :
    Psi n a (n * q + r) = psiB n a q r := by
  unfold Psi; rw [(divmod n q r hn h0 h1).1, (divmod n q r hn h0 h1).2]

/-- `cell` is Psi at the cell (a, nJ + r) for an unreduced residue r in [-2n, 3n) -/
theorem cell_eq (n a J r : Int) (hn : 5 ≤ n) (hr0 : -2 * n ≤ r) (hr1 : r < 3 * n) :
    cell n a J r = Psi n a (n * J + r) := by
  unfold cell
  by_cases c1 : r < -n
  · rw [ite_eq_left c1]
    have e : n * J + r = n * (J - 2) + (r + 2 * n) := by rw [Int.mul_sub]; omega
    rw [e, Psi_blk n a (J - 2) (r + 2 * n) (by omega) (by omega) (by omega)]
    by_cases z : r + 2 * n = 0
    · rw [ite_eq_left z, z, psiB_r0 n a _ hn]
    · rw [ite_eq_right z]
  rw [ite_eq_right c1]
  by_cases c2 : r < 0
  · rw [ite_eq_left c2]
    have e : n * J + r = n * (J - 1) + (r + n) := by rw [Int.mul_sub]; omega
    rw [e, Psi_blk n a (J - 1) (r + n) (by omega) (by omega) (by omega)]
    by_cases z : r + n = 0
    · rw [ite_eq_left z, z, psiB_r0 n a _ hn]
    · rw [ite_eq_right z]
  rw [ite_eq_right c2]
  by_cases c3 : r < n
  · rw [ite_eq_left c3, Psi_blk n a J r (by omega) (by omega) c3]
    by_cases z : r = 0
    · rw [ite_eq_left z, z, psiB_r0 n a _ hn]
    · rw [ite_eq_right z]
  rw [ite_eq_right c3]
  by_cases c4 : r < 2 * n
  · rw [ite_eq_left c4]
    have e : n * J + r = n * (J + 1) + (r - n) := by rw [Int.mul_add]; omega
    rw [e, Psi_blk n a (J + 1) (r - n) (by omega) (by omega) (by omega)]
    by_cases z : r - n = 0
    · rw [ite_eq_left z, z, psiB_r0 n a _ hn]
    · rw [ite_eq_right z]
  · rw [ite_eq_right c4]
    have e : n * J + r = n * (J + 2) + (r - 2 * n) := by rw [Int.mul_add]; omega
    rw [e, Psi_blk n a (J + 2) (r - 2 * n) (by omega) (by omega) (by omega)]
    by_cases z : r - 2 * n = 0
    · rw [ite_eq_left z, z, psiB_r0 n a _ hn]
    · rw [ite_eq_right z]

theorem rdS_eq (n a J r s : Int) (hn : 5 ≤ n) (hJ : 0 ≤ J) (hr0 : 1 ≤ r) (hr1 : r < n) (hs : 1 ≤ s)
    (hs1 : s ≤ n + 1) : rdS n a J r s = readS (Psi n) a (n * J + r) s := by
  unfold rdS readS
  by_cases c : J = 0 ∧ r < s
  · obtain ⟨rfl, c2⟩ := c
    rw [ite_eq_left ⟨rfl, c2⟩, Int.mul_zero, Int.zero_add, ite_eq_right (by omega),
      cell_eq n _ 0 _ hn (by omega) (by omega), Int.mul_zero, Int.zero_add]
  · rw [ite_eq_right c]
    have hd : s ≤ n * J + r := by
      by_cases j0 : J = 0
      · subst j0; rw [Int.mul_zero]; omega
      · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ J by omega) (show 0 ≤ n by omega)
        rw [Int.mul_one] at this; omega
    rw [ite_eq_left hd, cell_eq n a J _ hn (by omega) (by omega)]
    congr 1; omega

theorem rdU_eq (n a J r s : Int) (hn : 5 ≤ n) (hr0 : 0 ≤ r) (hr1 : r < n) (hs : 1 ≤ s)
    (hs1 : s ≤ n + 1) : rdU n a J r s = readU (Psi n) a (n * J + r) s := by
  unfold rdU readU
  rw [cell_eq n _ J _ hn (by omega) (by omega)]
  congr 1; omega

/-- the block rule at (a, J, r) is the cell rule at (a, nJ + r) -/
theorem rule_cell (n a J r : Int) (hn : 5 ≤ n) (hJ : 0 ≤ J) (hr0 : 0 ≤ r) (hr1 : r < n)
    (h : ruleB n a J r) : RuleAt n (Psi n) a (n * J + r) := by
  unfold RuleAt
  rw [Psi_blk n a J r (by omega) hr0 hr1, (divmod n J r (by omega) hr0 hr1).2]
  unfold ruleB at h
  rw [h]
  by_cases z : r = 0
  · subst z; rw [ite_eq_right (by omega)]; simp
  rw [ite_eq_left (by omega)]
  unfold liveB moves
  rw [rdS_eq n a J r 1 hn hJ (by omega) hr1 (by omega) (by omega),
    rdU_eq n a J r 1 hn hr0 hr1 (by omega) (by omega),
    rdS_eq n a J r 2 hn hJ (by omega) hr1 (by omega) (by omega),
    rdU_eq n a J r 2 hn hr0 hr1 (by omega) (by omega),
    rdS_eq n a J r n hn hJ (by omega) hr1 (by omega) (by omega),
    rdU_eq n a J r n hn hr0 hr1 (by omega) (by omega),
    rdS_eq n a J r (n + 1) hn hJ (by omega) hr1 (by omega) (by omega),
    rdU_eq n a J r (n + 1) hn hr0 hr1 (by omega) (by omega)]
  simp only [List.any, Bool.or_false, Bool.or_assoc]
  have : decide (r ≠ 0) = true := by simp [z]
  rw [this, Bool.true_and]

/-- Psi reads 0 on the rows a < 0 -/
theorem Psi_rowsNeg (n : Int) : RowsNeg (Psi n) := by
  intro a d ha; unfold Psi psiB; rw [ite_eq_left ha]

/-- `nmod` is the Euclidean remainder on its range -3b <= x < 7b -/
theorem nmod_eq_emod (x b : Int) (hb : 0 < b) (h0 : -3 * b ≤ x) (h1 : x < 7 * b) : nmod x b = x % b := by
  have key : ∀ q r : Int, r + b * q = x → 0 ≤ r → r < b → r = x % b :=
    fun q r e g0 g1 => ((Int.ediv_emod_unique hb).mpr ⟨e, g0, g1⟩).2.symm
  unfold nmod
  by_cases c : x < -2 * b
  · rw [ite_eq_left c]; exact key (-3) _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < -b
  · rw [ite_eq_left c]; exact key (-2) _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 0
  · rw [ite_eq_left c]; exact key (-1) _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < b
  · rw [ite_eq_left c]; exact key 0 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 2 * b
  · rw [ite_eq_left c]; exact key 1 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 3 * b
  · rw [ite_eq_left c]; exact key 2 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 4 * b
  · rw [ite_eq_left c]; exact key 3 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 5 * b
  · rw [ite_eq_left c]; exact key 4 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; by_cases c : x < 6 * b
  · rw [ite_eq_left c]; exact key 5 _ (by omega) (by omega) (by omega)
  rw [ite_eq_right c]; exact key 6 _ (by omega) (by omega) (by omega)

end F1
