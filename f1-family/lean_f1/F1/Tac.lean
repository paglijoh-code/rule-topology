/-
The leaf tactic: unfold the rule for Psi level by level and decide every if-then-else by omega from the
leaf's hypotheses (linear facts in M, A, Q, R): an `ite` is rewritten to its then/else branch when omega
proves its condition or its negation (simp with omega as discharger, pre-order, so that a discarded branch
is never visited).  Unfolding level by level keeps the discarded branches folded (small proof terms).
A leaf region of lp44 can be rationally feasible but contain no integer point; then the last step closes
the goal by omega from the hypotheses alone.  Only `unfold`, `simp`, `omega`, `rfl`.
-/
import F1.Defs

macro "f1_dec" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := omega) only
    [↓ite_eq_left, ↓ite_eq_right, ite_eq_left, ite_eq_right, Bool.or_true, Bool.true_or, Bool.or_false,
     Bool.false_or, Bool.not_true, Bool.not_false])

macro "f1_leaf" : tactic => `(tactic| (
  unfold F1.ruleB F1.liveB F1.rdS F1.rdU F1.cell
  f1_dec
  all_goals (try unfold F1.psiB)
  all_goals (try unfold F1.NN)
  all_goals (try f1_dec)
  all_goals (try unfold F1.top)
  all_goals (try unfold F1.G)
  all_goals (try unfold F1.front)
  all_goals (try f1_dec)
  all_goals (try unfold F1.Fb)
  all_goals (try unfold F1.nmod)
  all_goals (try unfold F1.NN)
  all_goals (try f1_dec)
  all_goals (try unfold F1.comb)
  all_goals (try f1_dec)
  all_goals (exfalso; omega)))
