import Mathlib

/-!
# The binomial tail used in Claims 1 and 8

`binomCdf p n j = ∑_{i<j} C(n,i) pⁱ (1-p)^(n-i)` is `Pr[Bin(n, p) < j]`. The paper's bound
`∑_{i=0}^{Q_s} C(C_s,i) (1-p)^(C_s-i) pⁱ` is `binomCdf p C_s (Q_s + 1)`.

The game proof uses `binomCdf` as a potential: one trial with success probability `q ≥ p`
maps the pair (trials left, successes still needed) `(n+1, j+1)` to `(n, j)` on success and to
`(n, j+1)` on failure, and `binomCdf_step` shows the potential does not increase on average.
This handles adaptively chosen trials, as the proofs of Claims 1 and 8 state: each trial succeeds
with probability at least `p` given the earlier ones.
-/

open Finset
open scoped ENNReal

noncomputable section

namespace Falcon

/-- `Pr[Bin(n, p) < j]`. -/
def binomCdf (p : ℝ≥0∞) (n j : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ range j, (n.choose i : ℝ≥0∞) * p ^ i * (1 - p) ^ (n - i)

@[simp] lemma binomCdf_zero_right (p : ℝ≥0∞) (n : ℕ) : binomCdf p n 0 = 0 := by
  simp [binomCdf]

@[simp] lemma binomCdf_zero_succ (p : ℝ≥0∞) (j : ℕ) : binomCdf p 0 (j + 1) = 1 := by
  rw [binomCdf, sum_range_succ']
  simp [Nat.choose_zero_succ]

lemma binomCdf_mono_right (p : ℝ≥0∞) (n : ℕ) {j j' : ℕ} (h : j ≤ j') :
    binomCdf p n j ≤ binomCdf p n j' :=
  sum_le_sum_of_subset (range_subset_range.2 h)

/-- Pascal recursion: `F(n+1, j+1) = p F(n, j) + (1-p) F(n, j+1)`. -/
theorem binomCdf_succ_succ (p : ℝ≥0∞) (n j : ℕ) :
    binomCdf p (n + 1) (j + 1) = p * binomCdf p n j + (1 - p) * binomCdf p n (j + 1) := by
  set s := 1 - p
  unfold binomCdf
  rw [sum_range_succ', sum_range_succ' _ j, mul_add, mul_sum, mul_sum]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right,
    Nat.cast_one, one_mul, pow_zero, Nat.sub_zero, mul_one]
  have h1 : ∀ i ∈ range j, (n.choose i : ℝ≥0∞) * p ^ (i + 1) * s ^ (n + 1 - (i + 1)) =
      p * ((n.choose i : ℝ≥0∞) * p ^ i * s ^ (n - i)) := by
    intro i _; rw [Nat.add_sub_add_right, pow_succ]; ring
  have h2 : ∀ i ∈ range j, (n.choose (i + 1) : ℝ≥0∞) * p ^ (i + 1) * s ^ (n + 1 - (i + 1)) =
      s * ((n.choose (i + 1) : ℝ≥0∞) * p ^ (i + 1) * s ^ (n - (i + 1))) := by
    intro i _
    rw [Nat.add_sub_add_right]
    rcases le_or_gt (i + 1) n with hi | hi
    · rw [show n - i = n - (i + 1) + 1 by omega, pow_succ]; ring
    · simp [Nat.choose_eq_zero_of_lt hi]
  rw [sum_congr rfl h1, sum_congr rfl h2, pow_succ]
  ring

/-- Averaging step: with success probability `q ≥ p` and `A ≤ B`,
`q A + (1-q) B ≤ p A + (1-p) B`. -/
lemma step_le {p q A B : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≤ 1) (hAB : A ≤ B) :
    q * A + (1 - q) * B ≤ p * A + (1 - p) * B := by
  have hsplit : 1 - p = (q - p) + (1 - q) := by rw [(tsub_add_tsub_cancel hq hpq).symm, add_comm]
  have hq' : q = p + (q - p) := (add_tsub_cancel_of_le hpq).symm
  calc q * A + (1 - q) * B = (p + (q - p)) * A + (1 - q) * B := by rw [← hq']
    _ = p * A + (q - p) * A + (1 - q) * B := by ring
    _ ≤ p * A + (q - p) * B + (1 - q) * B := by gcongr
    _ = p * A + (1 - p) * B := by rw [hsplit]; ring

/-- One trial with success probability `q ∈ [p, 1]` does not increase the binomial potential:
`q F(n, j) + (1-q) F(n, j+1) ≤ F(n+1, j+1)`. -/
theorem binomCdf_step {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≤ 1) (n j : ℕ) :
    q * binomCdf p n j + (1 - q) * binomCdf p n (j + 1) ≤ binomCdf p (n + 1) (j + 1) := by
  rw [binomCdf_succ_succ]
  exact step_le hpq hq (binomCdf_mono_right p n (Nat.le_succ j))

end Falcon
