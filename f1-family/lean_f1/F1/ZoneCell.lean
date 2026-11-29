/-
Theorem P, zone part, in cell coordinates: for every n = 6M+5, M >= 1, Psi satisfies the true-table rule
(RESULT.md section 2, with the reflection and rows a < 0 reading 0) at every cell (a, d) with
0 <= a <= 2n+1, d >= 0 and block d / n <= Z(a).  Hand-written glue: generated `zone_rule` (reflective checker, F1/Reflect) + `rule_cell`.
-/
import F1.Bridge
import F1.Gen2.Cases
namespace F1

theorem zone_cell (M a d : Int) (hM : 1 ≤ M) (ha0 : 0 ≤ a) (ha1 : a ≤ 2 * (5 + 6 * M) + 1) (hd : 0 ≤ d)
    (hZ : d / (5 + 6 * M) ≤ Zb (5 + 6 * M) a) : RuleAt (5 + 6 * M) (Psi (5 + 6 * M)) a d := by
  have hn : (0 : Int) < 5 + 6 * M := by omega
  have hq : 0 ≤ d / (5 + 6 * M) := Int.ediv_nonneg hd (by omega)
  have hr0 : 0 ≤ d % (5 + 6 * M) := Int.emod_nonneg d (by omega)
  have hr1 : d % (5 + 6 * M) < 5 + 6 * M := Int.emod_lt_of_pos d hn
  have h := rule_cell (5 + 6 * M) a (d / (5 + 6 * M)) (d % (5 + 6 * M)) (by omega) hq hr0 hr1
    (Gen2.zone_rule M a _ _ hM ha0 ha1 hq hZ hr0 hr1)
  have e : (5 + 6 * M) * (d / (5 + 6 * M)) + d % (5 + 6 * M) = d := by
    have := Int.mul_ediv_add_emod d (5 + 6 * M); omega
  rwa [e] at h

end F1
