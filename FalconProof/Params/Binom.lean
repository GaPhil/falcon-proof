import FalconProof.Params.Bounds
import FalconProof.Game.Binomial

/-!
# Lemma 12: the binomial term, condition (3) and equation (4)

* `binomTerm p C_s Q_s = ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i`, the binomial term of Lemma 12
  and of Theorems 1 and 2 (`binomCdf_ofReal_succ`).
* `cond3`: condition (3), `Q_s ≤ C_s p`; `lemma12_cond3_512`, `lemma12_cond3_1024`: it holds for
  the `C_s` of the proof of Lemma 12.
* `eq4`: equation (4), the Chernoff–Hoeffding bound
  `∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ (pC_s/Q_s)^{Q_s} ((1-p)C_s/(C_s-Q_s))^{C_s-Q_s}`
  under condition (3).
* `lemma12_eq4_512`, `lemma12_eq4_1024`: the right-hand side of (4) is at most `2^{-2^{44.98}}`
  and `2^{-2^{32.89}}`, the values in the proof of Lemma 12; `table3_512_58_eq4`: at most
  `2^{-2^{38.98}}` for the column `Q_s = 2^58`, `C_s = 2^58 + 2^44` of Table 3.
-/

open Real Finset

namespace Falcon

lemma two_rpow_split (a b : ℝ) : (2 : ℝ) ^ (-(a + b)) = (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (-b) := by
  rw [neg_add, Real.rpow_add two_pos]

/-! ### Lemma 12

The binomial term is `∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i`, bounded by the Chernoff–Hoeffding
theorem (equation (4)). -/

/-- The binomial term of Lemma 12, `∑_{i=0}^{j} C(n,i) (1-p)^{n-i} p^i`. -/
noncomputable def binomTerm (p : ℝ) (n j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), (n.choose i : ℝ) * (1 - p) ^ (n - i) * p ^ i

/-- The binomial term of Theorems 1 and 2, `binomCdf p C_s (Q_s + 1)`, is Lemma 12's sum. -/
lemma binomCdf_ofReal_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n j : ℕ) :
    binomCdf (ENNReal.ofReal p) n (j + 1) = ENNReal.ofReal (binomTerm p n j) := by
  unfold binomCdf binomTerm
  have h1p : 0 ≤ 1 - p := by linarith
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow h1p,
    ENNReal.ofReal_sub _ hp0, ENNReal.ofReal_one]
  ring

/-- Chernoff step: for `r ≥ 1`, `∑_{i ≤ j} C(n,i)(1-p)^{n-i} p^i ≤ r^j (p/r + 1 - p)^n`. -/
theorem binomTerm_le_chernoff {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 1 ≤ r) {n j : ℕ}
    (hj : j ≤ n) :
    binomTerm p n j ≤ r ^ j * (p / r + (1 - p)) ^ n := by
  have hr0 : 0 < r := by linarith
  have hq : 0 ≤ 1 - p := by linarith
  have hterm : ∀ i ∈ range (j + 1), (n.choose i : ℝ) * (1 - p) ^ (n - i) * p ^ i ≤
      r ^ j * ((n.choose i : ℝ) * (p / r) ^ i * (1 - p) ^ (n - i)) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hpow : r ^ i ≤ r ^ j := pow_le_pow_right₀ hr hij
    have : (p / r) ^ i * r ^ j = p ^ i * (r ^ j / r ^ i) := by
      rw [div_pow]; field_simp
    have h1 : 1 ≤ r ^ j / r ^ i := by
      rw [le_div_iff₀ (pow_pos hr0 i)]; simpa using hpow
    calc (n.choose i : ℝ) * (1 - p) ^ (n - i) * p ^ i
        = (n.choose i : ℝ) * (1 - p) ^ (n - i) * p ^ i * 1 := by ring
      _ ≤ (n.choose i : ℝ) * (1 - p) ^ (n - i) * p ^ i * (r ^ j / r ^ i) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ j * ((n.choose i : ℝ) * (p / r) ^ i * (1 - p) ^ (n - i)) := by
          rw [div_pow]; field_simp
  calc binomTerm p n j
      ≤ ∑ i ∈ range (j + 1), r ^ j * ((n.choose i : ℝ) * (p / r) ^ i * (1 - p) ^ (n - i)) :=
        sum_le_sum hterm
    _ ≤ ∑ i ∈ range (n + 1), r ^ j * ((n.choose i : ℝ) * (p / r) ^ i * (1 - p) ^ (n - i)) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun i _ _ => by positivity
    _ = r ^ j * (p / r + (1 - p)) ^ n := by
        rw [← mul_sum, add_pow]
        congr 1
        exact sum_congr rfl fun i _ => by ring

/-- Condition (3) of the proof of Lemma 12: `Q_s ≤ C_s · p_PreSmp,β`. -/
def cond3 (Qs Cs : ℕ) (p : ℝ) : Prop := (Qs : ℝ) ≤ Cs * p

/-- **Equation (4) (Chernoff–Hoeffding [Che52, Hoe63]).** Under condition (3),
`∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ (p C_s/Q_s)^{Q_s} ((1-p) C_s/(C_s - Q_s))^{C_s-Q_s}`.
Lean proves it, for `0 < p < 1` and `0 < Q_s < C_s`. -/
theorem eq4 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Cs Qs : ℕ} (hQs : 0 < Qs) (hQC : Qs < Cs)
    (h3 : cond3 Qs Cs p) :
    binomTerm p Cs Qs ≤ (p * Cs / Qs) ^ Qs * ((1 - p) * Cs / (Cs - Qs)) ^ (Cs - Qs) := by
  set n := Cs
  set j := Qs
  have hj0 : 0 < j := hQs
  have hjn : j < n := hQC
  have hcond : (j : ℝ) ≤ n * p := h3
  have hq : 0 < 1 - p := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnj : (0 : ℝ) < (n : ℝ) - j := by
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  set r := p * ((n : ℝ) - j) / (j * (1 - p)) with hr_def
  have hr : 1 ≤ r := by
    rw [hr_def, le_div_iff₀ (mul_pos hjR hq)]
    nlinarith
  have hr0 : 0 < r := by linarith
  refine (binomTerm_le_chernoff hp0.le hp1.le hr hjn.le).trans (le_of_eq ?_)
  have hpr : p / r = j * (1 - p) / ((n : ℝ) - j) := by
    rw [hr_def, div_div_eq_mul_div, div_eq_div_iff (mul_pos hp0 hnj).ne' hnj.ne']
    ring
  have hbase : p / r + (1 - p) = (1 - p) * n / ((n : ℝ) - j) := by
    rw [hpr, div_add' _ _ _ hnj.ne']
    congr 1
    ring
  rw [hbase]
  have hsplit : ((1 - p) * n / ((n : ℝ) - j)) ^ n =
      ((1 - p) * n / ((n : ℝ) - j)) ^ j * ((1 - p) * n / ((n : ℝ) - j)) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hjn.le]
  rw [hsplit, ← mul_assoc, ← mul_pow]
  congr 2
  rw [hr_def, div_mul_div_comm, div_eq_div_iff (mul_pos (mul_pos hjR hq) hnj).ne' hjR.ne']
  ring

/-- `2^-0.31 ≤ 0.807`. -/
lemma two_rpow_neg_031_le : (2 : ℝ) ^ (-(31 / 100 : ℝ)) ≤ 807 / 1000 := by
  rw [show (807 / 1000 : ℝ) = 1 - 193 / 1000 by norm_num, Real.rpow_le_iff_le_log two_pos
    (by norm_num)]
  have h := le_log_one_sub (y := 193 / 1000) (by norm_num) (by norm_num) 8
  have h2 := Real.log_two_gt_d9
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  nlinarith

/-- `2^-0.62 ≤ 0.6507`. -/
lemma two_rpow_neg_062_le : (2 : ℝ) ^ (-(62 / 100 : ℝ)) ≤ 6507 / 10000 := by
  rw [show (6507 / 10000 : ℝ) = 1 - 3493 / 10000 by norm_num, Real.rpow_le_iff_le_log two_pos
    (by norm_num)]
  have h := le_log_one_sub (y := 3493 / 10000) (by norm_num) (by norm_num) 14
  have h2 := Real.log_two_gt_d9
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  nlinarith

/-- Logarithmic form of equation (4): with `j = Q_s`, `n = C_s`, and `0 < j < n`, `0 < p < 1`,
`log RHS = j log(p n/j) + (n-j) log((1-p) n/(n-j))`. -/
lemma log_chRHS {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    log ((p * n / j) ^ j * ((1 - p) * n / (n - j)) ^ (n - j)) =
      j * log (p * n / j) + ((n : ℝ) - j) * log ((1 - p) * n / (n - j)) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  have hnj : (0 : ℝ) < (n : ℝ) - j := by
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  have hq : 0 < 1 - p := by linarith
  rw [Real.log_mul (pow_pos (by positivity) j).ne' (pow_pos (by positivity) _).ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hjn.le]

/-- **Worst case of equation (4).** Let `0 < j < n`, `d = n - j`, and `0 < q ≤ q₀ ≤ d/n`.
Then for `p = 1 - q`, the logarithm of the right-hand side of equation (4) is at most
`(1 - q₀) n - j + d (log(q₀ n/d))`, its value at `q = q₀` with `log(p n/j) ≤ p n/j - 1`. -/
lemma log_chRHS_le {q q₀ : ℝ} {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) (hq : 0 < q) (hqq : q ≤ q₀)
    (hq₀ : q₀ * n ≤ (n : ℝ) - j) (hq1 : q < 1) :
    log (((1 - q) * n / j) ^ j * (q * n / (n - j)) ^ (n - j)) ≤
      (1 - q₀) * n - j + ((n : ℝ) - j) * log (q₀ * n / (n - j)) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hj0.trans hjn
  have hnj : (0 : ℝ) < (n : ℝ) - j := by
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  have hq₀ : 0 < q₀ := hq.trans_le hqq
  have h1q : 0 < 1 - q := by linarith
  rw [show q * n / (n - j) = (1 - (1 - q)) * n / (n - j) by ring,
    log_chRHS (p := 1 - q) h1q (by linarith) hj0 hjn, show (1 : ℝ) - (1 - q) = q by ring]
  -- first term: j log((1-q) n/j) ≤ (1-q) n - j
  have hA : (j : ℝ) * log ((1 - q) * n / j) ≤ (1 - q) * n - j := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 - q) * n / j by positivity)
    have h := mul_le_mul_of_nonneg_left this hjR.le
    rwa [mul_sub, mul_div_cancel₀ _ hjR.ne', mul_one] at h
  -- second term: log(q n/d) = log(q₀ n/d) + log(q/q₀) ≤ log(q₀ n/d) + q/q₀ - 1
  have hsplit : log (q * n / (n - j)) = log (q₀ * n / (n - j)) + log (q / q₀) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hB : log (q / q₀) ≤ q / q₀ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  -- (q₀ - q) (n - d/q₀) ≤ 0
  have hkey : ((n : ℝ) - j) * (q / q₀ - 1) ≤ -(q₀ - q) * n := by
    have hd : ((n : ℝ) - j) / q₀ ≥ n := by rw [ge_iff_le, le_div_iff₀ hq₀]; linarith
    have : ((n : ℝ) - j) * (q / q₀ - 1) = -(q₀ - q) * (((n : ℝ) - j) / q₀) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ q₀ - q := by linarith
    nlinarith
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hB hnj.le]

set_option exponentiation.threshold 600 in
/-- `log(0.807·2^{-14}·n/d)` with `n = 2^64 + 2^50`, `d = 2^50` is at most its 8-term series
bound. -/
lemma log_q512_le :
    log ((807 / 1000 / 2 ^ 14) * (2 ^ 64 + 2 ^ 50) / ((2 ^ 64 + 2 ^ 50) - 2 ^ 64) : ℝ) ≤
      -2143700682 / 10000000000 := by
  have hx : ((807 / 1000 / 2 ^ 14) * (2 ^ 64 + 2 ^ 50) / ((2 ^ 64 + 2 ^ 50) - 2 ^ 64) : ℝ) =
      1 - (1 - 807 / 1000 * (2 ^ 14 + 1) / 2 ^ 14) := by norm_num
  rw [hx]
  have h := log_one_sub_le (y := 1 - 807 / 1000 * (2 ^ 14 + 1) / 2 ^ 14) (by norm_num)
    (by norm_num) 8
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  linarith

set_option exponentiation.threshold 600 in
/-- `log(0.6507·2^{-28}·n/d)` with `n = 2^64 + 2^36`, `d = 2^36` is at most its 10-term series
bound. -/
lemma log_q1024_le :
    log ((6507 / 10000 / 2 ^ 28) * (2 ^ 64 + 2 ^ 36) / ((2 ^ 64 + 2 ^ 36) - 2 ^ 64) : ℝ) ≤
      -4296907893 / 10000000000 := by
  have hx : ((6507 / 10000 / 2 ^ 28) * (2 ^ 64 + 2 ^ 36) / ((2 ^ 64 + 2 ^ 36) - 2 ^ 64) : ℝ) =
      1 - (1 - 6507 / 10000 * (2 ^ 28 + 1) / 2 ^ 28) := by norm_num
  rw [hx]
  have h := log_one_sub_le (y := 1 - 6507 / 10000 * (2 ^ 28 + 1) / 2 ^ 28) (by norm_num)
    (by norm_num) 10
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  linarith

/-- `2^0.98 ≤ 1.9725`. -/
lemma two_rpow_098_le : (2 : ℝ) ^ (98 / 100 : ℝ) ≤ 19725 / 10000 := by
  rw [Real.rpow_le_iff_le_log two_pos (by norm_num)]
  have h := le_log_one_sub (y := 1 - 19725 / 20000) (by norm_num) (by norm_num) 6
  have h3 := Real.log_two_gt_d9
  rw [show (1 : ℝ) - (1 - 19725 / 20000) = 19725 / 20000 by norm_num] at h
  rw [show (19725 / 10000 : ℝ) = 2 * (19725 / 20000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  nlinarith

/-- `2^0.89 ≤ 1.8532`. -/
lemma two_rpow_089_le : (2 : ℝ) ^ (89 / 100 : ℝ) ≤ 18532 / 10000 := by
  rw [Real.rpow_le_iff_le_log two_pos (by norm_num)]
  have h := le_log_one_sub (y := 1 - 18532 / 20000) (by norm_num) (by norm_num) 8
  have h3 := Real.log_two_gt_d9
  rw [show (1 : ℝ) - (1 - 18532 / 20000) = 18532 / 20000 by norm_num] at h
  rw [show (18532 / 10000 : ℝ) = 2 * (18532 / 20000) by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num at h ⊢
  nlinarith

/-- `p ≥ 1 - 2^-14.31` gives `1 - p ≤ 0.807 · 2^-14`. -/
lemma one_sub_le_512 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) :
    1 - p ≤ 807 / 1000 / 2 ^ 14 := by
  have hq0' : (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ 807 / 1000 / 2 ^ 14 := by
    have h := two_rpow_neg_031_le
    have : (2 : ℝ) ^ (-(1431 / 100 : ℝ)) = (2 : ℝ) ^ (-(14 : ℝ)) * (2 : ℝ) ^ (-(31 / 100 : ℝ)) := by
      rw [← two_rpow_split]; norm_num
    rw [this, show (2 : ℝ) ^ (-(14 : ℝ)) = 1 / 2 ^ 14 by rw [Real.rpow_neg two_pos.le]; norm_num]
    nlinarith
  linarith

/-- `p ≥ 1 - 2^-28.62` gives `1 - p ≤ 0.6507 · 2^-28`. -/
lemma one_sub_le_1024 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ p) :
    1 - p ≤ 6507 / 10000 / 2 ^ 28 := by
  have hq0' : (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ 6507 / 10000 / 2 ^ 28 := by
    have h := two_rpow_neg_062_le
    have : (2 : ℝ) ^ (-(2862 / 100 : ℝ)) = (2 : ℝ) ^ (-(28 : ℝ)) * (2 : ℝ) ^ (-(62 / 100 : ℝ)) := by
      rw [← two_rpow_split]; norm_num
    rw [this, show (2 : ℝ) ^ (-(28 : ℝ)) = 1 / 2 ^ 28 by rw [Real.rpow_neg two_pos.le]; norm_num]
    nlinarith
  linarith

/-- **Proof of Lemma 12, condition (3), Falcon⁺-512.** For `p ≥ 1 - 2^-14.31`,
`C_s := 2^64 + 2^50 ≥ 2^64/(1 - 2^-14.31) ≥ Q_s/p`. -/
theorem lemma12_cond3_512 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) :
    cond3 (2 ^ 64) (2 ^ 64 + 2 ^ 50) p := by
  have := one_sub_le_512 hp
  unfold cond3; push_cast; nlinarith

/-- **Proof of Lemma 12, condition (3), Falcon⁺-1024.** For `p ≥ 1 - 2^-28.62`,
`C_s := 2^64 + 2^36 ≥ Q_s/p`. -/
theorem lemma12_cond3_1024 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ p) :
    cond3 (2 ^ 64) (2 ^ 64 + 2 ^ 36) p := by
  have := one_sub_le_1024 hp
  unfold cond3; push_cast; nlinarith

/-- Table 3, column `Q_s = 2^58`: condition (3) for `C_s = 2^58 + 2^44` and
`p ≥ 1 - 2^-14.31`. -/
theorem table3_512_58_cond3 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) :
    cond3 (2 ^ 58) (2 ^ 58 + 2 ^ 44) p := by
  have := one_sub_le_512 hp
  unfold cond3; push_cast; nlinarith

set_option exponentiation.threshold 600 in
/-- **Proof of Lemma 12, the value of (4), Falcon⁺-512.** For `Q_s = 2^64`,
`C_s = 2^64 + 2^50` and `1 - 2^-14.31 ≤ p < 1`, the right-hand side of (4) is at most
`2^{-2^{44.98}}`. -/
theorem lemma12_eq4_512 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) (hp1 : p < 1) :
    (p * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ (2 ^ 64) *
        ((1 - p) * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) / (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ)))
          ^ (2 ^ 64 + 2 ^ 50 - 2 ^ 64) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (4498 / 100 : ℝ)) := by
  have hq := one_sub_le_512 hp
  have hqpos : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by
    have : (807 / 1000 / 2 ^ 14 : ℝ) < 1 := by norm_num
    linarith
  rw [le_two_rpow_iff (by positivity)]
  have hmain := log_chRHS_le (q := 1 - p) (q₀ := 807 / 1000 / 2 ^ 14) (n := 2 ^ 64 + 2 ^ 50)
    (j := 2 ^ 64) (by norm_num) (by norm_num) hqpos hq (by push_cast; norm_num) (by linarith)
  rw [show (1 - (1 - p)) = p by ring] at hmain
  have hl := log_q512_le
  have hpow := two_rpow_098_le
  have h2 := Real.log_two_lt_d9
  have h2pow : (2 : ℝ) ^ (4498 / 100 : ℝ) = 2 ^ 44 * (2 : ℝ) ^ (98 / 100 : ℝ) := by
    rw [show (4498 / 100 : ℝ) = 44 + 98 / 100 by norm_num, Real.rpow_add two_pos]; norm_num
  rw [h2pow]
  have hgoal : log (((p * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ)) / ((2 ^ 64 : ℕ) : ℝ)) ^ (2 ^ 64) *
      ((1 - p) * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) / (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ))) ^
        (2 ^ 64 + 2 ^ 50 - 2 ^ 64)) ≤
      (1 - 807 / 1000 / 2 ^ 14) * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ) +
        (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ)) *
          log (807 / 1000 / 2 ^ 14 * ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) /
            (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ))) := hmain
  refine hgoal.trans ?_
  push_cast
  have hl' : log (807 / 1000 / 2 ^ 14 * (2 ^ 64 + 2 ^ 50) / (2 ^ 64 + 2 ^ 50 - 2 ^ 64) : ℝ) ≤
      -2143700682 / 10000000000 := hl
  have hprod : (2 : ℝ) ^ (98 / 100 : ℝ) * log 2 ≤
      (19725 / 10000 : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul hpow (by norm_num at h2 ⊢; linarith) (Real.log_nonneg (by norm_num)) (by norm_num)
  have hd : (0 : ℝ) ≤ 2 ^ 64 + 2 ^ 50 - 2 ^ 64 := by norm_num
  have hm := mul_le_mul_of_nonneg_left hl' hd
  have hgoal2 : -(2 ^ 44 * (2 : ℝ) ^ (98 / 100 : ℝ)) * log 2 =
      -(2 ^ 44 : ℝ) * ((2 : ℝ) ^ (98 / 100 : ℝ) * log 2) := by ring
  rw [hgoal2]
  have h44 : (0 : ℝ) ≤ 2 ^ 44 := by norm_num
  have hP := mul_le_mul_of_nonneg_left hprod h44
  norm_num at hm hP ⊢
  calc (5431080635072512 / 25 : ℝ) + 1125899906842624 * log (2644539 / 3276800)
      ≤ 5431080635072512 / 25 + -(2357023826330341343232 / 9765625) := by gcongr
    _ ≤ -(17592186044416 * ((19725 / 10000 : ℝ) * (6931471808 / 10000000000))) := by norm_num
    _ ≤ -(17592186044416 * ((2 : ℝ) ^ (49 / 50 : ℝ) * log 2)) := neg_le_neg (by linarith)

set_option exponentiation.threshold 600 in
/-- **Proof of Lemma 12, the value of (4), Falcon⁺-1024.** For `Q_s = 2^64`,
`C_s = 2^64 + 2^36` and `1 - 2^-28.62 ≤ p < 1`, the right-hand side of (4) is at most
`2^{-2^{32.89}}`. -/
theorem lemma12_eq4_1024 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ p) (hp1 : p < 1) :
    (p * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ)) ^ (2 ^ 64) *
        ((1 - p) * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) / (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ)))
          ^ (2 ^ 64 + 2 ^ 36 - 2 ^ 64) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (3289 / 100 : ℝ)) := by
  have hq := one_sub_le_1024 hp
  have hqpos : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by
    have : (6507 / 10000 / 2 ^ 28 : ℝ) < 1 := by norm_num
    linarith
  rw [le_two_rpow_iff (by positivity)]
  have hmain := log_chRHS_le (q := 1 - p) (q₀ := 6507 / 10000 / 2 ^ 28) (n := 2 ^ 64 + 2 ^ 36)
    (j := 2 ^ 64) (by norm_num) (by norm_num) hqpos hq (by push_cast; norm_num) (by linarith)
  rw [show (1 - (1 - p)) = p by ring] at hmain
  have hl := log_q1024_le
  have hpow := two_rpow_089_le
  have h2 := Real.log_two_lt_d9
  have h2pow : (2 : ℝ) ^ (3289 / 100 : ℝ) = 2 ^ 32 * (2 : ℝ) ^ (89 / 100 : ℝ) := by
    rw [show (3289 / 100 : ℝ) = 32 + 89 / 100 by norm_num, Real.rpow_add two_pos]; norm_num
  rw [h2pow]
  have hgoal : log (((p * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ)) / ((2 ^ 64 : ℕ) : ℝ)) ^ (2 ^ 64) *
      ((1 - p) * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) / (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ))) ^
        (2 ^ 64 + 2 ^ 36 - 2 ^ 64)) ≤
      (1 - 6507 / 10000 / 2 ^ 28) * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ) +
        (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ)) *
          log (6507 / 10000 / 2 ^ 28 * ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) /
            (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) - ((2 ^ 64 : ℕ) : ℝ))) := hmain
  refine hgoal.trans ?_
  push_cast
  have hl' : log (6507 / 10000 / 2 ^ 28 * (2 ^ 64 + 2 ^ 36) / (2 ^ 64 + 2 ^ 36 - 2 ^ 64) : ℝ) ≤
      -4296907893 / 10000000000 := hl
  have hprod : (2 : ℝ) ^ (89 / 100 : ℝ) * log 2 ≤
      (18532 / 10000 : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul hpow (by norm_num at h2 ⊢; linarith) (Real.log_nonneg (by norm_num)) (by norm_num)
  have hd : (0 : ℝ) ≤ 2 ^ 64 + 2 ^ 36 - 2 ^ 64 := by norm_num
  have hm := mul_le_mul_of_nonneg_left hl' hd
  have hgoal2 : -(2 ^ 32 * (2 : ℝ) ^ (89 / 100 : ℝ)) * log 2 =
      -(2 ^ 32 : ℝ) * ((2 : ℝ) ^ (89 / 100 : ℝ) * log 2) := by ring
  rw [hgoal2]
  have h44 : (0 : ℝ) ≤ 2 ^ 32 := by norm_num
  have hP := mul_le_mul_of_nonneg_left hprod h44
  norm_num at hm hP ⊢
  nlinarith [hm, hP]

set_option exponentiation.threshold 600 in
/-- `log(0.807·2^{-14}·n/d)` with `n = 2^58 + 2^44`, `d = 2^44` (the same ratio `n/d = 2^14 + 1` as
for `2^64 + 2^50`). -/
lemma log_q58_le :
    log ((807 / 1000 / 2 ^ 14) * (2 ^ 58 + 2 ^ 44) / ((2 ^ 58 + 2 ^ 44) - 2 ^ 58) : ℝ) ≤
      -2143700682 / 10000000000 := by
  have : ((807 / 1000 / 2 ^ 14) * (2 ^ 58 + 2 ^ 44) / ((2 ^ 58 + 2 ^ 44) - 2 ^ 58) : ℝ) =
      (807 / 1000 / 2 ^ 14) * (2 ^ 64 + 2 ^ 50) / ((2 ^ 64 + 2 ^ 50) - 2 ^ 64) := by norm_num
  rw [this]
  exact log_q512_le

set_option exponentiation.threshold 600 in
/-- **Table 3, column `Q_s = 2^58`, the value of (4).** For `Q_s = 2^58`, `C_s = 2^58 + 2^44`
and `1 - 2^-14.31 ≤ p < 1`, the right-hand side of (4) is at most `2^{-2^{38.98}}`. -/
theorem table3_512_58_eq4 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) (hp1 : p < 1) :
    (p * ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) / ((2 ^ 58 : ℕ) : ℝ)) ^ (2 ^ 58) *
        ((1 - p) * ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) / (((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) - ((2 ^ 58 : ℕ) : ℝ)))
          ^ (2 ^ 58 + 2 ^ 44 - 2 ^ 58) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (3898 / 100 : ℝ)) := by
  have hq := one_sub_le_512 hp
  have hqpos : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by
    have : (807 / 1000 / 2 ^ 14 : ℝ) < 1 := by norm_num
    linarith
  rw [le_two_rpow_iff (by positivity)]
  have hmain := log_chRHS_le (q := 1 - p) (q₀ := 807 / 1000 / 2 ^ 14) (n := 2 ^ 58 + 2 ^ 44)
    (j := 2 ^ 58) (by norm_num) (by norm_num) hqpos hq (by push_cast; norm_num) (by linarith)
  rw [show (1 - (1 - p)) = p by ring] at hmain
  have hl := log_q58_le
  have hpow := two_rpow_098_le
  have h2 := Real.log_two_lt_d9
  have h2pow : (2 : ℝ) ^ (3898 / 100 : ℝ) = 2 ^ 38 * (2 : ℝ) ^ (98 / 100 : ℝ) := by
    rw [show (3898 / 100 : ℝ) = 38 + 98 / 100 by norm_num, Real.rpow_add two_pos]; norm_num
  rw [h2pow]
  refine hmain.trans ?_
  push_cast
  have hprod : (2 : ℝ) ^ (98 / 100 : ℝ) * log 2 ≤
      (19725 / 10000 : ℝ) * (6931471808 / 10000000000) :=
    mul_le_mul hpow (by norm_num at h2 ⊢; linarith) (Real.log_nonneg (by norm_num)) (by norm_num)
  have hd : (0 : ℝ) ≤ 2 ^ 58 + 2 ^ 44 - 2 ^ 58 := by norm_num
  have hm := mul_le_mul_of_nonneg_left hl hd
  have hgoal2 : -(2 ^ 38 * (2 : ℝ) ^ (98 / 100 : ℝ)) * log 2 =
      -(2 ^ 38 : ℝ) * ((2 : ℝ) ^ (98 / 100 : ℝ) * log 2) := by ring
  rw [hgoal2]
  have h38 : (0 : ℝ) ≤ 2 ^ 38 := by norm_num
  have hP := mul_le_mul_of_nonneg_left hprod h38
  norm_num at hm hP ⊢
  linarith

/-- For `p = 1` every term of the binomial sum has the factor `(1-p)^{n-i}` with `n - i > 0`,
so the sum is `0`. -/
lemma binomTerm_one {n j : ℕ} (hjn : j < n) : binomTerm 1 n j = 0 := by
  unfold binomTerm
  refine sum_eq_zero fun i hi => ?_
  have : 0 < n - i := by have := mem_range.1 hi; omega
  simp [zero_pow this.ne']

/-- **Proof of Lemma 12, Falcon⁺-512.** For `1 - 2^-14.31 ≤ p ≤ 1`, `Q_s = 2^64` and
`C_s = 2^64 + 2^50`, condition (3) holds, and by (4) the binomial term is at most
`2^{-2^{44.98}}`. -/
theorem lemma12_binom512 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) (hp1 : p ≤ 1) :
    binomTerm p (2 ^ 64 + 2 ^ 50) (2 ^ 64) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (4498 / 100 : ℝ)) := by
  rcases hp1.lt_or_eq with h | rfl
  · have hp0 : 0 < p := by have := one_sub_le_512 hp; norm_num at this; linarith
    exact (eq4 hp0 h (by norm_num) (by norm_num) (lemma12_cond3_512 hp)).trans
      (lemma12_eq4_512 hp h)
  · rw [binomTerm_one (by norm_num)]; positivity

/-- **Proof of Lemma 12, Falcon⁺-1024.** For `1 - 2^-28.62 ≤ p ≤ 1`, `Q_s = 2^64` and
`C_s = 2^64 + 2^36`, the binomial term is at most `2^{-2^{32.89}}`. -/
theorem lemma12_binom1024 {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ p) (hp1 : p ≤ 1) :
    binomTerm p (2 ^ 64 + 2 ^ 36) (2 ^ 64) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (3289 / 100 : ℝ)) := by
  rcases hp1.lt_or_eq with h | rfl
  · have hp0 : 0 < p := by have := one_sub_le_1024 hp; norm_num at this; linarith
    exact (eq4 hp0 h (by norm_num) (by norm_num) (lemma12_cond3_1024 hp)).trans
      (lemma12_eq4_1024 hp h)
  · rw [binomTerm_one (by norm_num)]; positivity

/-- **Table 3, column `Q_s = 2^58`.** For `1 - 2^-14.31 ≤ p ≤ 1`, `Q_s = 2^58` and
`C_s = 2^58 + 2^44`, the binomial term is at most `2^{-2^{38.98}}`. -/
theorem table3_512_58_binom {p : ℝ} (hp : 1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ p) (hp1 : p ≤ 1) :
    binomTerm p (2 ^ 58 + 2 ^ 44) (2 ^ 58) ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (3898 / 100 : ℝ)) := by
  rcases hp1.lt_or_eq with h | rfl
  · have hp0 : 0 < p := by have := one_sub_le_512 hp; norm_num at this; linarith
    exact (eq4 hp0 h (by norm_num) (by norm_num) (table3_512_58_cond3 hp)).trans
      (table3_512_58_eq4 hp h)
  · rw [binomTerm_one (by norm_num)]; positivity

/-- `2^{-2^e} ≤ 2^{-λ}` for `λ ≤ 2^e`. -/
lemma two_rpow_neg_two_rpow_le {e lam : ℝ} (h : lam ≤ (2 : ℝ) ^ e) :
    (2 : ℝ) ^ (-(2 : ℝ) ^ e) ≤ (2 : ℝ) ^ (-lam) :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg h)

end Falcon
