import Mathlib

/-!
# Elementary numerical bounds for `exp` and `log`

Rigorous two-sided bounds used to check the concrete numbers of Section 5:
* Taylor bounds for `exp x`, `|x| ≤ 1` (from `Real.exp_bound`);
* series bounds for `log (1 - y)`, `0 ≤ y < 1` (from `Real.abs_log_sub_add_sum_range_le`).
-/

open Real Finset

namespace Falcon

lemma exp_le_taylor {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    exp x ≤ (∑ m ∈ range n, x ^ m / m.factorial) + |x| ^ n * (n.succ / (n.factorial * n)) := by
  have := Real.exp_bound hx hn
  linarith [(abs_le.1 this).2]

lemma taylor_le_exp {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    (∑ m ∈ range n, x ^ m / m.factorial) - |x| ^ n * (n.succ / (n.factorial * n)) ≤ exp x := by
  have := Real.exp_bound hx hn
  linarith [(abs_le.1 this).1]

lemma log_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (n : ℕ) :
    log (1 - y) ≤ -(∑ i ∈ range n, y ^ (i + 1) / (i + 1)) + y ^ (n + 1) / (1 - y) := by
  have hy : |y| < 1 := by rwa [abs_of_nonneg h0]
  have := Real.abs_log_sub_add_sum_range_le hy n
  rw [abs_of_nonneg h0] at this
  linarith [(abs_le.1 this).2]

lemma le_log_one_sub {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (n : ℕ) :
    -(∑ i ∈ range n, y ^ (i + 1) / (i + 1)) - y ^ (n + 1) / (1 - y) ≤ log (1 - y) := by
  have hy : |y| < 1 := by rwa [abs_of_nonneg h0]
  have := Real.abs_log_sub_add_sum_range_le hy n
  rw [abs_of_nonneg h0] at this
  linarith [(abs_le.1 this).1]

/-- `x ≤ 2^e` iff `log x ≤ e · log 2` (for `x > 0`). -/
lemma le_two_rpow_iff {x e : ℝ} (hx : 0 < x) : x ≤ (2 : ℝ) ^ e ↔ log x ≤ e * log 2 := by
  rw [← Real.log_le_log_iff hx (by positivity), Real.log_rpow two_pos]

/-! ### The Falcon tail constant `τ² e^{1-τ²}` for `τ = 1.1` -/

/-- `τ² e^{1-τ²}` for `τ = 1.1`. -/
noncomputable def tailBase : ℝ := 121 / 100 * exp (-(21 / 100))

lemma tailBase_pos : 0 < tailBase := by unfold tailBase; positivity

/-- Upper Taylor bound for `exp(-0.21)` (8 terms). -/
lemma exp_neg_021_le :
    exp (-(21 / 100 : ℝ)) ≤ 8105842460247 / 10000000000000 := by
  have h := exp_le_taylor (x := -(21 / 100 : ℝ))
    (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num) (n := 8) (by norm_num)
  refine h.trans ?_
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
  rw [abs_neg, abs_of_pos (by norm_num)]
  norm_num

end Falcon
