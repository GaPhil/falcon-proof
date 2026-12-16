import FalconProof.Instance.PreSmp
import FalconProof.Cited.Lemma4

/-!
# The parameter sets of Falcon⁺-512 and Falcon⁺-1024

The parameters of Section 4.1 and its table of parameter sets (Table 2):

* `q = 12289`, `α = 1.17`, `τ = 1.1`;
* `ε = (Q_s · λ)^{-1/2}` with `Q_s = 2^64` (`falconEps λ`);
* `s = (1/π) · √(ln(4n(1+1/ε))/2) · α√q` (`falconS n ε`);
* `β = τ s √(2n)` (`falconBeta n s`).

`falconP k λ` is CoreFalcon⁺ over `R_q` with `n = 2^k`, these parameters and the FFO sampler as
`PreSmp`; Falcon⁺-512 is `falconP 9 128` and Falcon⁺-1024 is `falconP 10 256`.

* `falconS_ge`: by Lemma 4, `s ≥ η_ε(ℤ^{2n}) · α√q`.
* The values listed in the table: `ε = 2^-35.5` and `2^-36` (`falconEps_128`, `falconEps_256`),
  `s = 165.736617183` and `168.388571447` up to `2^-20` (`falconS_512`, `falconS_1024`), and
  `β = 5833.93` and `8382.44` to two decimals (`falconBeta_512`, `falconBeta_1024`).
-/

open Real

noncomputable section

namespace Falcon

instance : Fact (1 < 12289) := ⟨by norm_num⟩

/-- `ε = (Q_s · λ)^{-1/2}` with `Q_s = 2^64`. -/
def falconEps (lam : ℕ) : ℝ := (2 ^ 64 * (lam : ℝ)) ^ (-(1 / 2 : ℝ))

/-- `s = (1/π) · √(ln(4n(1+1/ε))/2) · α√q` with `α = 1.17` and `q = 12289`. -/
def falconS (n : ℕ) (ε : ℝ) : ℝ :=
  1 / π * √(log (4 * n * (1 + 1 / ε)) / 2) * (117 / 100 * √(12289 : ℝ))

/-- `β = τ s √(2n)` with `τ = 1.1`. -/
def falconBeta (n : ℕ) (s : ℝ) : ℝ := 11 / 10 * s * √(2 * n)

lemma falconEps_pos (lam : ℕ) [NeZero lam] : 0 < falconEps lam := by
  have : (0 : ℝ) < lam := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne lam))
  unfold falconEps; positivity

lemma falconS_pos (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) : 0 < falconS n ε := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 : 1 < 4 * (n : ℝ) * (1 + 1 / ε) := by
    have : 0 < 1 / ε := by positivity
    nlinarith
  have hl : 0 < log (4 * n * (1 + 1 / ε)) := log_pos h1
  unfold falconS; positivity

/-- **The choice of `s` (Lemma 4).** For `ε ∈ (0, 1)`, `s ≥ η_ε(ℤ^{2n}) · α√q`. -/
theorem falconS_ge (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    smoothingZn (Fin (2 * n)) ε * (117 / 100 * √((12289 : ℕ) : ℝ)) ≤ falconS n ε := by
  have h := lemma4 n hε hε1
  unfold falconS
  push_cast
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- CoreFalcon⁺ over `R_q`, `n = 2^k`, `q = 12289`, with the parameters `ε = falconEps λ`,
`s = falconS n ε`, `β = falconBeta n s`, and the FFO sampler as `PreSmp`. Falcon⁺-512 is
`falconP 9 128`, Falcon⁺-1024 is `falconP 10 256`. -/
def falconP (k lam : ℕ) [NeZero lam] (SK M Salt : Type) (gen : PMF (SK × Rq (2 ^ k) 12289))
    (trap : SK → Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) :
    Scheme SK (Rq (2 ^ k) 12289) M Salt (Rq (2 ^ k) 12289) (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ)
      (Fin (2 ^ k) → ℤ) :=
  falcon (2 ^ k) 12289 SK M Salt (falconBeta (2 ^ k) (falconS (2 ^ k) (falconEps lam)))
    (falconS (2 ^ k) (falconEps lam)) (falconS_pos _ (falconEps_pos lam)) gen
    (preSmpFFO k 12289 (falconS (2 ^ k) (falconEps lam)) trap)

/-! ### The values of the table of parameter sets -/

lemma falconEps_eq (m : ℕ) : falconEps (2 ^ m) = (2 : ℝ) ^ (-((64 + m : ℕ) / 2 : ℝ)) := by
  unfold falconEps
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← rpow_natCast, ← rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- `ε = 2^-35.5` for `λ = 128`. -/
theorem falconEps_128 : falconEps 128 = (2 : ℝ) ^ (-(71 / 2 : ℝ)) := by
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, falconEps_eq]; norm_num

/-- `ε = 2^-36` for `λ = 256`. -/
theorem falconEps_256 : falconEps 256 = (2 : ℝ) ^ (-(36 : ℝ)) := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, falconEps_eq]; norm_num

/-- `4n(1+1/ε) = 2^{(m+64)/2 + 2 + log n} (1 + ε)`, in the form used for the table:
`log(4n(1+1/ε)) = log(4n) + log(1/ε) + log(1+ε)`. -/
lemma log_four_n_eps {n : ℝ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) :
    log (4 * n * (1 + 1 / ε)) = log (4 * n) + log (1 / ε) + log (1 + ε) := by
  rw [← log_mul (by positivity) (by positivity), ← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- `s² = ln(4n(1+1/ε)) · α² q / (2π²)`. -/
lemma falconS_sq (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    falconS n ε ^ 2 = log (4 * n * (1 + 1 / ε)) * ((117 / 100) ^ 2 * 12289) / (2 * π ^ 2) := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have he : 0 < 1 / ε := by positivity
  have hl : 0 ≤ log (4 * n * (1 + 1 / ε)) := log_nonneg (by nlinarith)
  unfold falconS
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
  field_simp

/-- `lo ≤ x < hi` from the squares, for `0 ≤ lo`, `0 ≤ hi` and `0 ≤ x`. -/
lemma mem_of_sq {x lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hx : 0 ≤ x) (h1 : lo ^ 2 ≤ x ^ 2)
    (h2 : x ^ 2 < hi ^ 2) : lo ≤ x ∧ x < hi :=
  ⟨(pow_le_pow_iff_left₀ hlo hx two_ne_zero).1 h1,
    (pow_lt_pow_iff_left₀ hx hhi two_ne_zero).1 h2⟩

/-- `ln(4n(1+1/ε)) ∈ [c · ln 2, c · ln 2 + 2^-35]` for `4n = 2^a`, `1/ε = 2^b`, `c = a + b`,
`ε ≤ 2^-35`. -/
lemma log_bounds {n ε a b : ℝ} (hn : 0 < n) (hε : 0 < ε) (hε35 : ε ≤ 2 ^ (-(35 : ℝ)))
    (ha : 4 * n = 2 ^ a) (hb : 1 / ε = 2 ^ b) :
    (a + b) * log 2 ≤ log (4 * n * (1 + 1 / ε)) ∧
      log (4 * n * (1 + 1 / ε)) ≤ (a + b) * log 2 + 2 ^ (-(35 : ℝ)) := by
  rw [log_four_n_eps hn hε, ha, hb, log_rpow two_pos, log_rpow two_pos]
  have h0 : 0 ≤ log (1 + ε) := log_nonneg (by linarith)
  have h1 : log (1 + ε) ≤ ε := by
    have := log_le_sub_one_of_pos (show 0 < 1 + ε by linarith); linarith
  constructor <;> nlinarith

lemma two_rpow_neg_35 : (2 : ℝ) ^ (-(35 : ℝ)) = 1 / 2 ^ 35 := by
  rw [rpow_neg (by norm_num)]; norm_num

/-- `s = 165.736617183` for Falcon⁺-512, up to `2^-20`. -/
theorem falconS_512 :
    165736617183 / 10 ^ 9 - 2 ^ (-(20 : ℝ)) ≤ falconS 512 (falconEps 128) ∧
      falconS 512 (falconEps 128) < 165736617183 / 10 ^ 9 + 2 ^ (-(20 : ℝ)) := by
  have hε := falconEps_128
  have hε0 : 0 < falconEps 128 := falconEps_pos 128
  have hε35 : falconEps 128 ≤ 2 ^ (-(35 : ℝ)) := by
    rw [hε]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  obtain ⟨hl1, hl2⟩ := log_bounds (n := (512 : ℕ)) (a := 11) (b := 71 / 2) (by norm_num) hε0 hε35
    (by norm_num) (by rw [hε, one_div, ← rpow_neg (by norm_num), neg_neg])
  have hsq := falconS_sq 512 hε0
  rw [two_rpow_neg_35] at hl2
  have h20 : (2 : ℝ) ^ (-(20 : ℝ)) = 1 / 2 ^ 20 := by rw [rpow_neg (by norm_num)]; norm_num
  rw [h20]
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have hpi2 : (3.14159265358979323846 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2' : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by nlinarith
  refine mem_of_sq (by norm_num) (by norm_num) (falconS_pos 512 hε0).le ?_ ?_
  · rw [hsq, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hsq, div_lt_iff₀ (by positivity)]
    nlinarith

/-- `s = 168.388571447` for Falcon⁺-1024, up to `2^-20`. -/
theorem falconS_1024 :
    168388571447 / 10 ^ 9 - 2 ^ (-(20 : ℝ)) ≤ falconS 1024 (falconEps 256) ∧
      falconS 1024 (falconEps 256) < 168388571447 / 10 ^ 9 + 2 ^ (-(20 : ℝ)) := by
  have hε := falconEps_256
  have hε0 : 0 < falconEps 256 := falconEps_pos 256
  have hε35 : falconEps 256 ≤ 2 ^ (-(35 : ℝ)) := by
    rw [hε]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  obtain ⟨hl1, hl2⟩ := log_bounds (n := (1024 : ℕ)) (a := 12) (b := 36) (by norm_num) hε0 hε35
    (by norm_num) (by rw [hε, one_div, ← rpow_neg (by norm_num), neg_neg])
  have hsq := falconS_sq 1024 hε0
  rw [two_rpow_neg_35] at hl2
  have h20 : (2 : ℝ) ^ (-(20 : ℝ)) = 1 / 2 ^ 20 := by rw [rpow_neg (by norm_num)]; norm_num
  rw [h20]
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have hpi2 : (3.14159265358979323846 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  have hpi2' : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by nlinarith
  refine mem_of_sq (by norm_num) (by norm_num) (falconS_pos 1024 hε0).le ?_ ?_
  · rw [hsq, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hsq, div_lt_iff₀ (by positivity)]
    nlinarith

/-- `β = 5833.93` for Falcon⁺-512, to two decimals. -/
theorem falconBeta_512 :
    5833925 / 1000 ≤ falconBeta 512 (falconS 512 (falconEps 128)) ∧
      falconBeta 512 (falconS 512 (falconEps 128)) < 5833935 / 1000 := by
  obtain ⟨h1, h2⟩ := falconS_512
  have h20 : (2 : ℝ) ^ (-(20 : ℝ)) = 1 / 2 ^ 20 := by rw [rpow_neg (by norm_num)]; norm_num
  rw [h20] at h1 h2
  have hr : √(2 * ((512 : ℕ) : ℝ)) = 32 := by
    rw [show 2 * ((512 : ℕ) : ℝ) = 32 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  unfold falconBeta
  rw [hr]
  constructor <;> linarith

/-- `β = 8382.44` for Falcon⁺-1024, to two decimals. -/
theorem falconBeta_1024 :
    8382435 / 1000 ≤ falconBeta 1024 (falconS 1024 (falconEps 256)) ∧
      falconBeta 1024 (falconS 1024 (falconEps 256)) < 8382445 / 1000 := by
  obtain ⟨h1, h2⟩ := falconS_1024
  have h20 : (2 : ℝ) ^ (-(20 : ℝ)) = 1 / 2 ^ 20 := by rw [rpow_neg (by norm_num)]; norm_num
  rw [h20] at h1 h2
  have hs0 : 0 ≤ falconS 1024 (falconEps 256) := (falconS_pos 1024 (falconEps_pos 256)).le
  have hβ0 : 0 ≤ falconBeta 1024 (falconS 1024 (falconEps 256)) := by
    unfold falconBeta; positivity
  have hsq : falconBeta 1024 (falconS 1024 (falconEps 256)) ^ 2 =
      121 / 100 * 2048 * falconS 1024 (falconEps 256) ^ 2 := by
    unfold falconBeta
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
    norm_num
    ring
  refine mem_of_sq (by norm_num) (by norm_num) hβ0 ?_ ?_
  · rw [hsq]; nlinarith
  · rw [hsq]; nlinarith

end Falcon
