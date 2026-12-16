import FalconProof.Params.Lemma12

/-!
# Corollaries 3–6, Section 5.4 and Table 3

Here `ε` is the smoothing error of the samplers (the paper's `ϵ`) and `x` the probability to
which a Rényi argument is applied (the paper's `ε` in Corollaries 3–6).

* Corollaries 3–6 (`cor3`–`cor6`): for `r_p = R_{a_p}(PreSmp ‖ D)` and
  `r_u = R_{a_u}(U(R_q) ‖ Q_h)` (`rP`, `rU` of Theorem 1, the maxima over keys and syndromes),
  bounded by Corollaries 1 and 2 at every order `a ≥ 2` (and finite for `a ∈ (1, 2)` by
  `prenyi_mono`), the Rényi argument for `r^{C_s} x^{(a-1)/a}` loses at most 3.5 (resp. 4) bits
  for every `x ≥ 2^-λ`. As in their proofs, each states that the derivative of the loss
  `C_s log₂(1 + 2aε̄²) + λ/a` vanishes exactly at the order of equation (5)
  (`loss_deriv_zero_iff`), the value of that order to the stated precision
  (`cor3_order`–`cor6_order`), and the bit loss of Lemma 11, whose minimum over `a > 1` is at
  most the loss at the order of the corollary (`cor_bits`, with the loss
  `cor3_loss`–`cor6_loss`). `table3_512_58_bits_p` and
  `table3_512_58_bits_u` are the same statements for Table 3's column `Q_s = 2^58`.
* Section 5.4: `sec54_cs_lt` (`C_s < 2Q_s`), `sec54_salt` (the salt term has success ratio
  `≤ 2^-λ` when `k ≥ log(4Q_s) + λ`), `sec54_salt_512`, `sec54_salt_1024` (`k = 320`; for
  Falcon⁺-1024 the ratio is at most `(1 + 2^-28)² · 2^-256`) and `sec54_limit_1024` (the
  statistical terms limit Falcon⁺-1024 to 256 bits).
* Table 3: `table3_512_58`, `table3_512_64`, `table3_1024_64` (and `table3_1024_64_comp` for the
  270 bits of the computational term). Each assembles all terms of Theorem 1, with the Rényi
  terms from Lemma 11 applied to the games `G₃` and `G₂` of its proof (`table3_main`) with
  Corollaries 1 and 2 and the corollaries of its column, the binomial term from
  Lemma 12, and the salt term from Section 5.4. It states the final row as a success ratio: for
  every running time `t ≥ Q_s + Q_H`, `Adv^{UF-CMA}/t ≤ 2^-κ`, given the R-ISIS assumption in the
  same form, `Adv^{R-ISIS}(B) ≤ t · 2^-λ` (the reduction `B` runs in time `t_B ≈ t`).
-/

open scoped ENNReal
open Real

noncomputable section

namespace Falcon

/-! ### Corollaries 3–6: the loss and the order -/

/-- `ε ≤ 2^-35` from `ε² ≤ 2^-71`. -/
lemma eps_le_of_sq {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 71) : ε ≤ 1 / 2 ^ 35 := by
  nlinarith

/-- `ε̄² = ε²/(1-ε)² ∈ [c, c/(1-b)²]` for `ε² = c` and `0 ≤ ε ≤ b < 1`. -/
lemma ybar_mem {ε b c : ℝ} (hε0 : 0 ≤ ε) (hb : ε ≤ b) (hb1 : b < 1) (hc : ε ^ 2 = c) :
    c ≤ ε ^ 2 / (1 - ε) ^ 2 ∧ ε ^ 2 / (1 - ε) ^ 2 ≤ c / (1 - b) ^ 2 :=
  ⟨hc ▸ sq_le_ybar hε0 (by linarith), ybar_le hb hb1 hc.le⟩

/-- The Rényi argument of Corollaries 3–6: Lemma 11 (`lemma11`) for `Pr[E₁] = x ≥ 2^-λ`,
`Pr[E₂] = p₂` and `R_a ∈ [1, ∞)` for every `a > 1`, with the minimum over `a > 1` bounded by
the loss at the order `a₀`: for `R_{a₀} ≤ 1 + 2a₀ε²/(1-ε)²` and a bound `ℓ` on
`C_s log₂(1 + 2a₀ε²/(1-ε)²) + λ/a₀`, `-log₂ p₂ ≥ -log₂ x - ℓ`. -/
lemma cor_bits {ε x a₀ lam ℓ p₂ : ℝ} (Cs : ℕ) (R : ℝ → ℝ) (hR : ∀ a, 1 < a → 1 ≤ R a)
    (ha₀ : 1 < a₀) (hr : R a₀ ≤ 1 + 2 * a₀ * ε ^ 2 / (1 - ε) ^ 2) (hlam : 0 ≤ lam)
    (hx : (2 : ℝ) ^ (-lam) ≤ x) (hp₂ : 0 < p₂)
    (h : ∀ a, 1 < a → p₂ ≤ R a ^ Cs * x ^ ((a - 1) / a))
    (hloss : (Cs : ℝ) * logb 2 (1 + 2 * a₀ * ε ^ 2 / (1 - ε) ^ 2) + lam / a₀ ≤ ℓ) :
    -logb 2 x - ℓ ≤ -logb 2 p₂ := by
  have h11 := lemma11 hx hp₂ R hR h
  have hbdd : BddBelow (Set.range fun a : Set.Ioi (1 : ℝ) => (Cs : ℝ) * logb 2 (R a) + lam / a) :=
    ⟨0, by
      rintro _ ⟨a, rfl⟩
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (logb_nonneg one_lt_two (hR a a.2)))
        (div_nonneg hlam (zero_le_one.trans (Set.mem_Ioi.1 a.2).le))⟩
  have hinf := ciInf_le hbdd ⟨a₀, ha₀⟩
  have hlog : (Cs : ℝ) * logb 2 (R a₀) ≤ Cs * logb 2 (1 + 2 * a₀ * ε ^ 2 / (1 - ε) ^ 2) :=
    mul_le_mul_of_nonneg_left (logb_le_logb_of_le one_lt_two (by linarith [hR a₀ ha₀]) hr)
      (Nat.cast_nonneg _)
  simp only at hinf
  linarith

/-- **Proof of Corollary 3, the loss.** For `ε² ≤ 2^-71`, `C_s = 2^64 + 2^50`, `λ = 120` and
`a_p = 72.96`, `C_s log₂(1 + 2a_pε̄²) + λ/a_p ≤ 3.29`. -/
theorem cor3_loss {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 71) :
    ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * logb 2 (1 + 2 * (7296 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      120 / (7296 / 100) ≤ 329 / 100 := by
  have hb := eps_le_of_sq hε0 hε
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7296 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7296 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7296 / 100)) * ((1 / 2 ^ 71) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (329 / 100 - 120 / (7296 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- **Proof of Corollary 3, the order.** For `λ = 120`, `ε = (2^64 · 128)^{-1/2}` and
`C_s = 2^64 + 2^50`, the order of equation (5) lies in `[72.955, 72.965]`: it is `72.96` to two
decimals. -/
theorem cor3_order {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ))) :
    72955 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 50) 120 (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 64 + 2 ^ 50) 120 (ε ^ 2 / (1 - ε) ^ 2) ≤ 72965 / 1000 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Proof of Corollary 4, the loss.** For `ε² ≤ 2^-71`, `C_s = 2^64 + 2^50`, `λ = 116.5` and
`a_u = 71.73`, the loss is at most `3.25`. -/
theorem cor4_loss {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 71) :
    ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * logb 2 (1 + 2 * (7173 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      (233 / 2) / (7173 / 100) ≤ 325 / 100 := by
  have hb := eps_le_of_sq hε0 hε
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7173 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7173 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (2 * (7173 / 100)) * ((1 / 2 ^ 71) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (325 / 100 - (233 / 2) / (7173 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- **Proof of Corollary 4, the order.** For `λ = 116.5`, `ε = (2^64 · 128)^{-1/2}` and
`C_s = 2^64 + 2^50`, the order of equation (5) lies in `[71.88, 71.89]`. The paper states
`a_u ≈ 71.73`, which is the order of equation (5) for `λ = 116`. -/
theorem cor4_order {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ))) :
    7188 / 100 ≤ eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (ε ^ 2 / (1 - ε) ^ 2) ≤ 7189 / 100 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Proof of Corollary 5, the loss.** For `ε² ≤ 2^-72`, `C_s = 2^64 + 2^36`, `λ = 278` and
`a_p = 157.05`, the loss is at most 4 bits. -/
theorem cor5_loss {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 72) :
    ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * logb 2 (1 + 2 * (15705 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      278 / (15705 / 100) ≤ 4 := by
  have hb : ε ≤ 1 / 2 ^ 35 := eps_le_of_sq hε0 (hε.trans (by norm_num))
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15705 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15705 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15705 / 100)) * ((1 / 2 ^ 72) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (4 - 278 / (15705 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- **Proof of Corollary 5, the order.** For `λ = 278`, `ε = (2^64 · 256)^{-1/2}` and
`C_s = 2^64 + 2^36`, the order of equation (5) lies in `[157.045, 157.055]`. -/
theorem cor5_order {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ))) :
    157045 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 278 (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 64 + 2 ^ 36) 278 (ε ^ 2 / (1 - ε) ^ 2) ≤ 157055 / 1000 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- **Proof of Corollary 6, the loss.** For `ε² ≤ 2^-72`, `C_s = 2^64 + 2^36`, `λ = 274` and
`a_u = 155.92`, the loss is at most 4 bits. -/
theorem cor6_loss {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 72) :
    ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * logb 2 (1 + 2 * (15592 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      274 / (15592 / 100) ≤ 4 := by
  have hb : ε ≤ 1 / 2 ^ 35 := eps_le_of_sq hε0 (hε.trans (by norm_num))
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15592 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15592 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (2 * (15592 / 100)) * ((1 / 2 ^ 72) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (4 - 274 / (15592 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- **Proof of Corollary 6, the order.** For `λ = 274`, `ε = (2^64 · 256)^{-1/2}` and
`C_s = 2^64 + 2^36`, the order of equation (5) lies in `[155.915, 155.925]`. -/
theorem cor6_order {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ))) :
    155915 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 274 (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 64 + 2 ^ 36) 274 (ε ^ 2 / (1 - ε) ^ 2) ≤ 155925 / 1000 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Table 3, column `Q_s = 2^58`: orders and losses -/

/-- Table 3, Falcon⁺-512 with `Q_s = 2^58` (`C_s = 2^58 + 2^44`, `λ = 120`): the loss at
`a_p = 583.67` is at most `0.42`. -/
theorem table3_512_58_loss_p {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 71) :
    ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * logb 2 (1 + 2 * (58367 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      120 / (58367 / 100) ≤ 42 / 100 := by
  have hb := eps_le_of_sq hε0 hε
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58367 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58367 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58367 / 100)) * ((1 / 2 ^ 71) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (42 / 100 - 120 / (58367 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- Table 3, Falcon⁺-512 with `Q_s = 2^58`: the loss at `a_u = 582.46` for `λ = 119.5` is at most
`0.42`. -/
theorem table3_512_58_loss_u {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ^ 2 ≤ 1 / 2 ^ 71) :
    ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * logb 2 (1 + 2 * (58246 / 100) * ε ^ 2 / (1 - ε) ^ 2) +
      (239 / 2) / (58246 / 100) ≤ 42 / 100 := by
  have hb := eps_le_of_sq hε0 hε
  have hy := ybar_le hb (by norm_num) hε
  refine loss_le_of _ (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 by norm_num]) ?_ (by norm_num)
  have h2 := log_two_gt_d9
  calc ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58246 / 100) * ε ^ 2 / (1 - ε) ^ 2)
      = ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58246 / 100)) * (ε ^ 2 / (1 - ε) ^ 2) := by ring
    _ ≤ ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (2 * (58246 / 100)) * ((1 / 2 ^ 71) / (1 - 1 / 2 ^ 35) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
    _ ≤ (42 / 100 - (239 / 2) / (58246 / 100)) * 0.6931471803 := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left h2.le (by norm_num)

/-- Table 3, Falcon⁺-512 with `Q_s = 2^58`: the order of equation (5) for `λ = 120` lies in
`[583.665, 583.675]` (the table: `a_p = 583.67`). -/
theorem table3_512_58_order_p {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ))) :
    583665 / 1000 ≤ eq5Order (2 ^ 58 + 2 ^ 44) 120 (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 58 + 2 ^ 44) 120 (ε ^ 2 / (1 - ε) ^ 2) ≤ 583675 / 1000 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Table 3, Falcon⁺-512 with `Q_s = 2^58`: the order of equation (5) for `λ = 119.5` lies in
`[582.455, 582.465]` (the table: `a_u = 582.46`). -/
theorem table3_512_58_order_u {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ))) :
    582455 / 1000 ≤ eq5Order (2 ^ 58 + 2 ^ 44) (239 / 2) (ε ^ 2 / (1 - ε) ^ 2) ∧
      eq5Order (2 ^ 58 + 2 ^ 44) (239 / 2) (ε ^ 2 / (1 - ε) ^ 2) ≤ 582465 / 1000 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hb := eps_le_of_sq hε0.le (hε2.trans_le (by norm_num))
  obtain ⟨hu0, hu1⟩ := ybar_mem hε0.le hb (by norm_num) hε2
  exact eq5Order_mem_of (by norm_num) (by norm_num) (by norm_num) hu0 hu1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Section 5.4: the salt term -/

/-- **Section 5.4: `C_s < 2Q_s`** for the three columns of Table 3 (Corollaries 3–6). -/
theorem sec54_cs_lt :
    (2 ^ 58 + 2 ^ 44 : ℕ) < 2 * 2 ^ 58 ∧ (2 ^ 64 + 2 ^ 50 : ℕ) < 2 * 2 ^ 64 ∧
      (2 ^ 64 + 2 ^ 36 : ℕ) < 2 * 2 ^ 64 := by
  norm_num

/-- **Section 5.4, the salt term.** If `C_s < 2Q_s` and `k ≥ log(4Q_s) + λ`, then
`C_s(C_s + Q_H)/2^k` has success ratio at most `2^-λ` for every running time `t ≥ Q_s + Q_H`. -/
theorem sec54_salt {Qs Cs QH t k lam : ℝ} (hQs : 0 < Qs) (hCs0 : 0 ≤ Cs) (hCs : Cs < 2 * Qs)
    (hQH : 0 ≤ QH) (ht : Qs + QH ≤ t) (hk : logb 2 (4 * Qs) + lam ≤ k) :
    Cs * (Cs + QH) / 2 ^ k / t ≤ (2 : ℝ) ^ (-lam) := by
  have ht0 : 0 < t := by linarith
  have h1 : Cs * (Cs + QH) ≤ 4 * Qs * t := by nlinarith
  have h2 : 4 * Qs * 2 ^ lam ≤ (2 : ℝ) ^ k := by
    calc 4 * Qs * 2 ^ lam = (2 : ℝ) ^ (logb 2 (4 * Qs) + lam) := by
          rw [rpow_add two_pos, rpow_logb two_pos (by norm_num) (by positivity)]
      _ ≤ (2 : ℝ) ^ k := rpow_le_rpow_of_exponent_le one_le_two hk
  rw [div_div, div_le_iff₀ (by positivity), rpow_neg two_pos.le]
  calc Cs * (Cs + QH) ≤ 4 * Qs * t := h1
    _ = (2 ^ lam)⁻¹ * (4 * Qs * 2 ^ lam * t) := by
        field_simp
    _ ≤ (2 ^ lam)⁻¹ * (2 ^ k * t) := by gcongr

/-- `log₂(4 · 2^m) = m + 2`. -/
lemma logb_four_mul (m : ℕ) : logb 2 (4 * 2 ^ m) = m + 2 := by
  rw [show (4 : ℝ) * 2 ^ m = 2 ^ (m + 2) by ring, logb_pow, logb_self_eq_one one_lt_two]
  push_cast; ring

/-- **Section 5.4 for Falcon⁺-512 (`k = 320`).** With `Q_s = 2^64`, `C_s = 2^64 + 2^50` and
`k = 320 ≥ log(4Q_s) + 254`, the salt term has success ratio at most `2^-254`, so it gives
`λ = 128` bits with no loss. -/
theorem sec54_salt_512 {QH t : ℝ} (hQH : 0 ≤ QH) (ht : 2 ^ 64 + QH ≤ t) :
    (2 ^ 64 + 2 ^ 50) * ((2 ^ 64 + 2 ^ 50) + QH) / 2 ^ (320 : ℝ) / t ≤ (2 : ℝ) ^ (-(254 : ℝ)) :=
  sec54_salt (by norm_num) (by norm_num) (by norm_num) hQH ht
    (by rw [logb_four_mul]; norm_num)

/-- **Section 5.4 for Falcon⁺-1024 (`k = 320`).** With `Q_s = 2^64` and `C_s = 2^64 + 2^36`, the
salt term has success ratio at most `(1 + 2^-28)² · 2^-256`, which is 256 bits up to a loss of
less than a bit. The rule of `sec54_salt` alone gives 254 bits here, since `log(4Q_s) + 256 = 322`;
this bound uses `C_s = (1 + 2^-28) Q_s` and `t ≥ Q_s + Q_H`. -/
theorem sec54_salt_1024 {QH t : ℝ} (hQH : 0 ≤ QH) (ht : 2 ^ 64 + QH ≤ t) :
    (2 ^ 64 + 2 ^ 36) * ((2 ^ 64 + 2 ^ 36) + QH) / 2 ^ (320 : ℝ) / t ≤
      (1 + 2 ^ (-(28 : ℝ))) ^ 2 * (2 : ℝ) ^ (-(256 : ℝ)) := by
  set δ : ℝ := 2 ^ (-(28 : ℝ)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- `C_s = (1 + δ) Q_s` with `δ = 2^-28`, so `C_s + Q_H ≤ (1 + δ) t`
  have hCs : (2 ^ 64 + 2 ^ 36 : ℝ) = (1 + δ) * 2 ^ 64 := by
    rw [hδ, rpow_neg two_pos.le]; norm_num
  have h1 : (1 + δ) * 2 ^ 64 + QH ≤ (1 + δ) * t := by
    nlinarith [mul_nonneg hδ0 hQH, mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ 1 + δ)]
  rw [hCs, show (2 : ℝ) ^ (320 : ℝ) = 2 ^ 320 by
      rw [show (320 : ℝ) = ((320 : ℕ) : ℝ) by norm_num, rpow_natCast],
    rpow_neg two_pos.le, show ((2 : ℝ) ^ (256 : ℝ)) = 2 ^ 256 by norm_num, div_div,
    div_le_iff₀ (mul_pos (by positivity) (by linarith [show (0 : ℝ) < 2 ^ 64 by norm_num]))]
  calc (1 + δ) * 2 ^ 64 * ((1 + δ) * 2 ^ 64 + QH) ≤ (1 + δ) * 2 ^ 64 * ((1 + δ) * t) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + δ) ^ 2 * (2 ^ 256)⁻¹ * (2 ^ 320 * t) := by
        field_simp

/-- **Section 5.4: the statistical terms limit Falcon⁺-1024 to 256 bits.** For `Q_s = 2^64`,
`C_s = 2^64 + 2^36`, `k = 320`, every `Q_H` and the running time `t = Q_s + Q_H`, the salt term
`C_s(C_s + Q_H)/2^k` of Theorem 1 has success ratio above `2^-256`. -/
theorem sec54_limit_1024 {QH : ℝ} (hQH : 0 ≤ QH) :
    (2 : ℝ) ^ (-(256 : ℝ)) <
      (2 ^ 64 + 2 ^ 36) * ((2 ^ 64 + 2 ^ 36) + QH) / 2 ^ (320 : ℝ) / (2 ^ 64 + QH) := by
  rw [show (2 : ℝ) ^ (320 : ℝ) = 2 ^ 320 by
    rw [show (320 : ℝ) = ((320 : ℕ) : ℝ) by norm_num, rpow_natCast],
    rpow_neg two_pos.le, show ((2 : ℝ) ^ (256 : ℝ)) = 2 ^ 256 by norm_num, div_div,
    lt_div_iff₀ (by positivity)]
  calc (2 ^ 256 : ℝ)⁻¹ * (2 ^ 320 * (2 ^ 64 + QH)) = 2 ^ 64 * (2 ^ 64 + QH) := by
        rw [← mul_assoc, show (2 : ℝ) ^ 320 = 2 ^ 64 * 2 ^ 256 by rw [← pow_add]]
        field_simp
    _ < (2 ^ 64 + 2 ^ 36) * ((2 ^ 64 + 2 ^ 36) + QH) := by nlinarith

/-! ### Corollaries 3–6 for the scheme -/

variable {SK PK M Salt C V T : Type} [Fintype C] [Nonempty C]

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [Fintype C] in
/-- The bound of Corollary 1 on every `R_{a_p}(PreSmp ‖ D)` gives `1 ≤ r_p ≤ R < ∞`. -/
lemma rP_mem {a R : ℝ} (ha : 1 < a)
    (hrp : ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤ ENNReal.ofReal R) :
    S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal ∧ (S.rP a).toReal ≤ R := by
  have hle : S.rP a ≤ ENNReal.ofReal R :=
    iSup₂_le fun k hk => iSup_le fun c => hrp k ((PMF.mem_support_iff _ _).1 hk) c
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨k, hk⟩ := S.gen.support_nonempty
  have h1 : 1 ≤ S.rP a := (one_le_prenyi ha _ _).trans (le_iSup₂_of_le (f := fun k
    (_ : k ∈ S.gen.support) => ⨆ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c)) k hk
    (le_iSup (fun c => prenyi a (S.preSmp k.1 c) (S.dLat k.2 c)) (Classical.arbitrary C)))
  have hR : 0 ≤ R := zero_le_one.trans (ENNReal.one_le_ofReal.1 (h1.trans hle))
  exact ⟨hne, by simpa using ENNReal.toReal_mono hne h1, ENNReal.toReal_le_of_le_ofReal hR hle⟩

/-- The bound of Corollary 2 on every `R_{a_u}(U(R_q) ‖ Q_h)` gives `1 ≤ r_u ≤ R < ∞`. -/
lemma rU_mem {a R : ℝ} (ha : 1 < a)
    (hru : ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C) (S.gauss.map (S.f k.2)) ≤
      ENNReal.ofReal R) :
    S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal ∧ (S.rU a).toReal ≤ R := by
  have hle : S.rU a ≤ ENNReal.ofReal R :=
    iSup₂_le fun k hk => hru k ((PMF.mem_support_iff _ _).1 hk)
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨k, hk⟩ := S.gen.support_nonempty
  have h1 : 1 ≤ S.rU a := (one_le_prenyi ha _ _).trans (le_iSup₂ (f := fun k
    (_ : k ∈ S.gen.support) => prenyi a (PMF.uniformOfFintype C) (S.gauss.map (S.f k.2))) k hk)
  have hR : 0 ≤ R := zero_le_one.trans (ENNReal.one_le_ofReal.1 (h1.trans hle))
  exact ⟨hne, by simpa using ENNReal.toReal_mono hne h1, ENNReal.toReal_le_of_le_ofReal hR hle⟩

omit [Fintype C] in
/-- The bound of Corollary 1 at every order `a ≥ 2` gives `1 ≤ r_p < ∞` at every order `a > 1`:
for `a < 2`, `R_a(PreSmp ‖ D) ≤ R_2(PreSmp ‖ D)` (`prenyi_mono`). -/
lemma rP_fin {ε : ℝ}
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) {a : ℝ} (ha : 1 < a) :
    S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal := by
  rcases le_or_gt 2 a with h2 | h2
  · exact (S.rP_mem ha (hrp a h2)).imp_right fun h => h.1
  · exact (S.rP_mem ha fun k hk c =>
      (prenyi_mono ha h2.le _ _).trans (hrp 2 le_rfl k hk c)).imp_right fun h => h.1

/-- The bound of Corollary 2 at every order `a ≥ 2` gives `1 ≤ r_u < ∞` at every order `a > 1`:
for `a < 2`, `R_a(U(R_q) ‖ Q_h) ≤ R_2(U(R_q) ‖ Q_h)` (`prenyi_mono`). -/
lemma rU_fin {ε : ℝ}
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) {a : ℝ}
    (ha : 1 < a) : S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal := by
  rcases le_or_gt 2 a with h2 | h2
  · exact (S.rU_mem ha (hru a h2)).imp_right fun h => h.1
  · exact (S.rU_mem ha fun k hk =>
      (prenyi_mono ha h2.le _ _).trans (hru 2 le_rfl k hk)).imp_right fun h => h.1

omit [Fintype C] in
/-- **Corollary 3 (Rényi loss for Falcon⁺-512, preimage sampler, in Theorem 1).** For
`x ≥ 2^-λ = 2^-120` (the paper's `ε`), `r_p = R_{a_p}(PreSmp ‖ D)`, `C_s = 2^64 + 2^50` and the
parameters for Falcon⁺-512 (`ε = (2^64 · 128)^{-1/2}`, with Corollary 1,
`R_a(PreSmp ‖ D) ≤ 1 + 2aε²/(1-ε)²` for every `a ≥ 2`), the Rényi argument for
`r_p^{C_s} x^{(a_p-1)/a_p}` loses at most 3.5 bits for an order `a_p ≈ 72.96`.

Following the proof, the statement has three parts: for `a > 1` the derivative of the loss
`C_s log₂(1 + 2aε̄²) + λ/a` vanishes exactly at the order of equation (5); that order lies in
`[72.955, 72.965]`; and Lemma 11 loses at most 3.5 bits: every `p₂ > 0` with
`p₂ ≤ r_p^{C_s} x^{(a_p-1)/a_p}` at every order `a_p > 1` has `-log₂ p₂ ≥ -log₂ x - 3.5`, since
the minimum of Lemma 11 is at most the loss at `a_p = 72.96`. -/
theorem cor3 {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + 120 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) 120 (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (72955 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 50) 120 (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) 120 (ε ^ 2 / (1 - ε) ^ 2) ≤ 72965 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(120 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rP a).toReal ^ (2 ^ 64 + 2 ^ 50) * x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le hε71) (by norm_num) hε2).1
  obtain ⟨-, -, h2⟩ := S.rP_mem (by norm_num) (hrp (7296 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), cor3_order hε, fun x hx p₂ hp₂ h => ?_⟩
  -- Lemma 11 at the order `a_p = 72.96`, with the loss of the proof (`≤ 3.29`)
  exact cor_bits (2 ^ 64 + 2 ^ 50) (fun a => (S.rP a).toReal) (fun a ha => (S.rP_fin hrp ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h
    ((cor3_loss hε0.le hε71).trans (by norm_num : (329 / 100 : ℝ) ≤ 35 / 10))

/-- **Corollary 4 (Rényi loss for Falcon⁺-512, uniformity, in Theorem 1).** For
`x ≥ 2^-λ = 2^-116.5`, `r_u = R_{a_u}(U(R_q) ‖ U_h)`, `C_s = 2^64 + 2^50` and the parameters for
Falcon⁺-512 (with Corollary 2, `R_a(U(R_q) ‖ U_h) ≤ 1 + 2aε²/(1-ε)²` for every `a ≥ 2`), the
Rényi argument for `r_u^{C_s} x^{(a_u-1)/a_u}` loses at most 3.5 bits for an order `a_u ≈ 71.73`.

In the three parts of `cor3`: the order of equation (5) for `λ = 116.5` lies in `[71.88, 71.89]`;
the paper's `a_u ≈ 71.73` is the order of equation (5) for `λ = 116`. Lemma 11 loses at most
3.5 bits, with the minimum bounded by the loss at the paper's order `a_u = 71.73`. -/
theorem cor4 {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + (233 / 2) / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (7188 / 100 ≤ eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (ε ^ 2 / (1 - ε) ^ 2) ≤ 7189 / 100) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(233 / 2 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rU a).toReal ^ (2 ^ 64 + 2 ^ 50) * x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le hε71) (by norm_num) hε2).1
  obtain ⟨-, -, h2⟩ := S.rU_mem (by norm_num) (hru (7173 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), cor4_order hε, fun x hx p₂ hp₂ h => ?_⟩
  exact cor_bits (2 ^ 64 + 2 ^ 50) (fun a => (S.rU a).toReal) (fun a ha => (S.rU_fin hru ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h
    ((cor4_loss hε0.le hε71).trans (by norm_num : (325 / 100 : ℝ) ≤ 35 / 10))

omit [Fintype C] in
/-- **Corollary 5 (Rényi loss for Falcon⁺-1024, preimage sampler, in Theorem 1).** For
`x ≥ 2^-λ = 2^-278`, `r_p = R_{a_p}(PreSmp ‖ D)`, `C_s = 2^64 + 2^36` and the parameters for
Falcon⁺-1024 (`ε = (2^64 · 256)^{-1/2}`, with Corollary 1), the Rényi argument for
`r_p^{C_s} x^{(a_p-1)/a_p}` loses at most 4 bits for an order `a_p ≈ 157.05`; in the three parts
of `cor3`, the order of equation (5) lies in `[157.045, 157.055]`. -/
theorem cor5 {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + 278 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 278 (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (157045 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 278 (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 278 (ε ^ 2 / (1 - ε) ^ 2) ≤ 157055 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(278 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rP a).toReal ^ (2 ^ 64 + 2 ^ 36) * x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hε72 : ε ^ 2 ≤ 1 / 2 ^ 72 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le (hε72.trans (by norm_num))) (by norm_num)
    hε2).1
  obtain ⟨-, -, h2⟩ := S.rP_mem (by norm_num) (hrp (15705 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), cor5_order hε, fun x hx p₂ hp₂ h => ?_⟩
  exact cor_bits (2 ^ 64 + 2 ^ 36) (fun a => (S.rP a).toReal) (fun a ha => (S.rP_fin hrp ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h (cor5_loss hε0.le hε72)

/-- **Corollary 6 (Rényi loss for Falcon⁺-1024, uniformity, in Theorem 1).** For
`x ≥ 2^-λ = 2^-274`, `r_u = R_{a_u}(U(R_q) ‖ U_h)`, `C_s = 2^64 + 2^36` and the parameters for
Falcon⁺-1024 (with Corollary 2), the Rényi argument for `r_u^{C_s} x^{(a_u-1)/a_u}` loses at
most 4 bits for an order `a_u ≈ 155.92`; in the three parts of `cor3`, the order of
equation (5) lies in `[155.915, 155.925]`. -/
theorem cor6 {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + 274 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 274 (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (155915 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 274 (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 274 (ε ^ 2 / (1 - ε) ^ 2) ≤ 155925 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(274 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rU a).toReal ^ (2 ^ 64 + 2 ^ 36) * x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hε72 : ε ^ 2 ≤ 1 / 2 ^ 72 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le (hε72.trans (by norm_num))) (by norm_num)
    hε2).1
  obtain ⟨-, -, h2⟩ := S.rU_mem (by norm_num) (hru (15592 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), cor6_order hε, fun x hx p₂ hp₂ h => ?_⟩
  exact cor_bits (2 ^ 64 + 2 ^ 36) (fun a => (S.rU a).toReal) (fun a ha => (S.rU_fin hru ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h (cor6_loss hε0.le hε72)

omit [Fintype C] in
/-- **Table 3, Falcon⁺-512 with `Q_s = 2^58`, preimage sampler**, in the form of Corollary 3:
for `x ≥ 2^-120`, `C_s = 2^58 + 2^44` and `r_p = R_{a_p}(PreSmp ‖ D)` bounded by Corollary 1, the
order of equation (5) lies in `[583.665, 583.675]`, and Lemma 11 loses at most 0.5 bits, with
the minimum bounded by the loss at `a_p = 583.67`. -/
theorem table3_512_58_bits_p {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 58 + 2 ^ 44 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + 120 / a) 0 a ↔
          a = eq5Order (2 ^ 58 + 2 ^ 44) 120 (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (583665 / 1000 ≤ eq5Order (2 ^ 58 + 2 ^ 44) 120 (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 58 + 2 ^ 44) 120 (ε ^ 2 / (1 - ε) ^ 2) ≤ 583675 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(120 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rP a).toReal ^ (2 ^ 58 + 2 ^ 44) * x ^ ((a - 1) / a)) →
          -logb 2 x - 1 / 2 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le hε71) (by norm_num) hε2).1
  obtain ⟨-, -, h2⟩ := S.rP_mem (by norm_num) (hrp (58367 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), table3_512_58_order_p hε,
    fun x hx p₂ hp₂ h => ?_⟩
  exact cor_bits (2 ^ 58 + 2 ^ 44) (fun a => (S.rP a).toReal) (fun a ha => (S.rP_fin hrp ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h
    ((table3_512_58_loss_p hε0.le hε71).trans (by norm_num : (42 / 100 : ℝ) ≤ 1 / 2))

/-- **Table 3, Falcon⁺-512 with `Q_s = 2^58`, uniformity**, in the form of Corollary 4: for
`x ≥ 2^-119.5`, `C_s = 2^58 + 2^44` and `r_u = R_{a_u}(U(R_q) ‖ U_h)` bounded by Corollary 2, the
order of equation (5) lies in `[582.455, 582.465]`, and Lemma 11 loses at most 0.5 bits, with
the minimum bounded by the loss at `a_u = 582.46`. -/
theorem table3_512_58_bits_u {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2)) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 58 + 2 ^ 44 : ℝ) *
        logb 2 (1 + 2 * a * (ε ^ 2 / (1 - ε) ^ 2)) + (239 / 2) / a) 0 a ↔
          a = eq5Order (2 ^ 58 + 2 ^ 44) (239 / 2) (ε ^ 2 / (1 - ε) ^ 2))) ∧
      (582455 / 1000 ≤ eq5Order (2 ^ 58 + 2 ^ 44) (239 / 2) (ε ^ 2 / (1 - ε) ^ 2) ∧
        eq5Order (2 ^ 58 + 2 ^ 44) (239 / 2) (ε ^ 2 / (1 - ε) ^ 2) ≤ 582465 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(239 / 2 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (S.rU a).toReal ^ (2 ^ 58 + 2 ^ 44) * x ^ ((a - 1) / a)) →
          -logb 2 x - 1 / 2 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hu := (ybar_mem hε0.le (eps_le_of_sq hε0.le hε71) (by norm_num) hε2).1
  obtain ⟨-, -, h2⟩ := S.rU_mem (by norm_num) (hru (58246 / 100) (by norm_num))
  refine ⟨fun a ha => loss_deriv_zero_iff (by norm_num) (by norm_num)
    (lt_of_lt_of_le (by norm_num) hu) (by linarith), table3_512_58_order_u hε,
    fun x hx p₂ hp₂ h => ?_⟩
  exact cor_bits (2 ^ 58 + 2 ^ 44) (fun a => (S.rU a).toReal) (fun a ha => (S.rU_fin hru ha).2)
    (by norm_num) h2 (by norm_num) hx hp₂ h
    ((table3_512_58_loss_u hε0.le hε71).trans (by norm_num : (42 / 100 : ℝ) ≤ 1 / 2))

/-! ### Table 3 -/

variable [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T]

/-- A bit loss in the form of Corollaries 3–6, `-log₂ x - ℓ ≤ -log₂ y`, is `y ≤ 2^ℓ x`. -/
lemma le_of_bits {x y ℓ : ℝ} (hx : 0 < x) (hy : 0 < y) (h : -logb 2 x - ℓ ≤ -logb 2 y) :
    y ≤ 2 ^ ℓ * x := by
  have : logb 2 y ≤ logb 2 (2 ^ ℓ * x) := by
    rw [logb_mul (by positivity) hx.ne', logb_rpow two_pos (by norm_num)]; linarith
  exact (logb_le_logb one_lt_two hy (by positivity)).1 this

/-- **A Rényi hop of Theorem 1 with Lemma 11.** If `Pr[E₂] ≤ (r_a^{C_s} Pr[E₁])^{(a-1)/a}` for
every order `a > 1` with `1 ≤ r_a < ∞` (Claims 3 and 4), `Pr[E₁] ≤ x`, and the bound `hcor` of
a corollary at `x` (Lemma 11 with `R_a = r_a` and loss `ℓ`), then `Pr[E₂] ≤ 2^ℓ x`. -/
lemma hop_le {p₁ p₂ : ℝ≥0∞} {r : ℝ → ℝ≥0∞} {x ℓ : ℝ} (Cs : ℕ) (hx : 0 < x)
    (hr : ∀ a, 1 < a → r a ≠ ⊤ ∧ 1 ≤ (r a).toReal)
    (h : ∀ a, 1 < a → p₂ ≤ (r a ^ Cs * p₁) ^ ((a - 1) / a)) (h₁ : p₁ ≤ ENNReal.ofReal x)
    (hcor : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (r a).toReal ^ Cs * x ^ ((a - 1) / a)) →
      -logb 2 x - ℓ ≤ -logb 2 p) :
    p₂ ≤ ENNReal.ofReal (2 ^ ℓ * x) := by
  -- `Pr[E₂] ≤ r_a^{C_s} x^{(a-1)/a}` in `ℝ`, for every `a > 1`
  have hreal : ∀ a, 1 < a → p₂ ≠ ⊤ ∧ p₂.toReal ≤ (r a).toReal ^ Cs * x ^ ((a - 1) / a) := by
    intro a ha
    obtain ⟨hne, h1⟩ := hr a ha
    have he0 : 0 ≤ (a - 1) / a := div_nonneg (by linarith) (by linarith)
    have he1 : (a - 1) / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hR1 : 1 ≤ (r a).toReal ^ Cs := one_le_pow₀ h1
    have hle : p₂ ≤ ENNReal.ofReal (((r a).toReal ^ Cs * x) ^ ((a - 1) / a)) := by
      refine (h a ha).trans ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) he0, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
      exact ENNReal.rpow_le_rpow (by gcongr) he0
    refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
    calc p₂.toReal ≤ ((r a).toReal ^ Cs * x) ^ ((a - 1) / a) :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hle
      _ = ((r a).toReal ^ Cs) ^ ((a - 1) / a) * x ^ ((a - 1) / a) :=
          mul_rpow (by positivity) hx.le
      _ ≤ (r a).toReal ^ Cs * x ^ ((a - 1) / a) := by
          gcongr
          calc ((r a).toReal ^ Cs) ^ ((a - 1) / a) ≤ ((r a).toReal ^ Cs) ^ (1 : ℝ) :=
                rpow_le_rpow_of_exponent_le hR1 he1
            _ = (r a).toReal ^ Cs := rpow_one _
  obtain ⟨hne, -⟩ := hreal 2 one_lt_two
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases ENNReal.toReal_nonneg.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_bits hx h0 (hcor _ h0 fun a ha => (hreal a ha).2)

/-- **The main term of Theorem 1 with Lemma 11 (Section 5.3).** Let `r_u, r_p ∈ [1, ∞)` at every
order `a > 1` and let the R-ISIS advantage be at most `x = t · 2^-λ`. Claims 5 and 6 give
`Pr[G₄ ⇒ 1] ≤ x`. Claim 4 at every order and the corollary for the preimage sampler at `x`
(`hp`, Lemma 11 for `E₂ = (G₃ ⇒ 1)`, loss `ℓ_p`) give `Pr[G₃ ⇒ 1] ≤ y = t · 2^-λ'` for
`λ' ≤ λ - ℓ_p`. Claim 3 at every order and the corollary for uniformity at `y` (`hu`, Lemma 11
for `E₂ = (G₂ ⇒ 1)`, loss `ℓ_u`) give `Pr[G₂ ⇒ 1] ≤ t · 2^-(λ' - ℓ_u)`, for every cap `L`. -/
theorem table3_main (A : Adversary PK M Salt C T) (Cs Qs QH L : ℕ) {t lam lam' ℓp ℓu : ℝ}
    (ht : 0 < t) (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign Qs QH tr)
    (hru : ∀ a, 1 < a → S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal)
    (hrp : ∀ a, 1 < a → S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal)
    (hISIS : S.advISIS (QH + 1) (S.redB A Cs L) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)))
    (hp : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rP a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam)) ^ ((a - 1) / a)) → -logb 2 (t * (2 : ℝ) ^ (-lam)) - ℓp ≤ -logb 2 p)
    (hlam : lam' ≤ lam - ℓp)
    (hu : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rU a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam')) ^ ((a - 1) / a)) →
        -logb 2 (t * (2 : ℝ) ^ (-lam')) - ℓu ≤ -logb 2 p) :
    (Thm1.game2 S A Cs L).toOuterMeasure {x | S.Win x ∧ St.Alive Cs x.2.2} ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu))) := by
  set F : Set (Outcome PK M Salt C T) := {x | S.Win x ∧ St.Alive Cs x.2.2}
  -- Claims 5 and 6
  have h4 : (Thm1.game4 S A Cs L).toOuterMeasure F ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)) := by
    rw [S.claim5 A Cs L F]; exact (S.claim6 A Cs L Qs QH hA).trans hISIS
  -- Claim 4 at every order and the corollary for the preimage sampler
  have h3 : (Thm1.game3 S A Cs L).toOuterMeasure F ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam')) := by
    refine (hop_le Cs (by positivity) hrp (fun a ha => S.claim4 ha (hrp a ha).1 A Cs L F) h4
      hp).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (2 : ℝ) ^ ℓp * (t * (2 : ℝ) ^ (-lam)) = t * (2 : ℝ) ^ (ℓp + -lam) := by
          rw [rpow_add two_pos]; ring
      _ ≤ t * (2 : ℝ) ^ (-lam') := mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) ht.le
  -- Claim 3 at every order and the corollary for uniformity
  refine (hop_le Cs (by positivity) hru (fun a ha => S.claim3 ha (hru a ha).1 A Cs L F) h3
    hu).trans_eq ?_
  rw [show -(lam' - ℓu) = ℓu + -lam' by ring, rpow_add two_pos]
  congr 1; ring

/-- **The bound of Theorem 1 with the Rényi terms evaluated.** With `r_u, r_p ∈ [1, ∞)` at
every order `a > 1`, `p = p_PreSmp,β`, a bound `B` on the binomial term, a bound `S'` on the
success ratio of the salt term, an R-ISIS advantage `≤ t · 2^-λ` and the corollaries `hp`, `hu`
of `table3_main`, `Adv^{UF-CMA} ≤ t · 2^-(λ' - ℓ_u) + B + t · S'`. The proof is that of
Theorem 1: Claims 1 and 2, then Claims 3–6 with Lemma 11 (`table3_main`). -/
theorem table3_bound (A : Adversary PK M Salt C T) (Cs Qs QH : ℕ) {t lam lam' ℓp ℓu B
    S' : ℝ} (ht : 1 ≤ t)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign Qs QH tr)
    (hru : ∀ a, 1 < a → S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal)
    (hrp : ∀ a, 1 < a → S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal)
    (hbin : binomTerm S.pPreSmp.toReal Cs Qs ≤ B) (k : ℕ) (hSalt : Fintype.card Salt = 2 ^ k)
    (hsalt : (Cs : ℝ) * (Cs + QH) / 2 ^ (k : ℝ) / t ≤ S')
    (hISIS : S.advISIS (QH + 1) (S.redB A Cs (Cs + 1)) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)))
    (hp : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rP a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam)) ^ ((a - 1) / a)) → -logb 2 (t * (2 : ℝ) ^ (-lam)) - ℓp ≤ -logb 2 p)
    (hlam : lam' ≤ lam - ℓp)
    (hu : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rU a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam')) ^ ((a - 1) / a)) →
        -logb 2 (t * (2 : ℝ) ^ (-lam')) - ℓu ≤ -logb 2 p) :
    S.advUFlim A ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu)) + B + t * S') := by
  have hne : S.pPreSmp ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top S.pPreSmp_le_one
  have hp1 : S.pPreSmp.toReal ≤ 1 := (S.toReal_pPreSmp_mem (x := 0) (by simp)).2
  have hB0 : 0 ≤ B := by
    refine le_trans (Finset.sum_nonneg fun i _ => ?_) hbin
    have := ENNReal.toReal_nonneg (a := S.pPreSmp)
    have : 0 ≤ 1 - S.pPreSmp.toReal := by linarith
    positivity
  have ht0 : 0 < t := by linarith
  have hsalt2 : (Cs : ℝ) * (Cs + QH) / 2 ^ (k : ℝ) ≤ t * S' := by
    rw [div_div, div_le_iff₀ (by positivity)] at hsalt
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS0 : 0 ≤ t * S' := le_trans (by positivity) hsalt2
  -- the binomial term
  have hbin' : binomCdf S.pPreSmp Cs (Qs + 1) ≤ ENNReal.ofReal B := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hne]
    rw [binomCdf_ofReal_succ ENNReal.toReal_nonneg hp1]
    exact ENNReal.ofReal_le_ofReal hbin
  -- the salt term
  have hsalt' : (Cs : ℝ≥0∞) * ((Cs + QH : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≤
      ENNReal.ofReal (t * S') := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by
        exact_mod_cast Fintype.card_pos)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hSalt]
    push_cast
    rw [← rpow_natCast]
    exact hsalt2
  refine Filter.limsup_le_of_le (h := (Filter.eventually_gt_atTop Cs).mono fun L hL => ?_)
  -- Claims 1 and 2, then Claims 3–6 with Lemma 11
  have h1 := (absDiff_le_iff.1 (S.claim1 A Cs L Qs QH hA S.Win)).1
  have h2 := (absDiff_le_iff.1 (S.claim2 A Cs L Qs QH hA S.Win)).1
  have hmain := S.table3_main A Cs Qs QH L ht0 hA hru hrp (S.redB_eq A Cs hL ▸ hISIS) hp hlam hu
  calc S.advUF A L ≤ (ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu))) + ENNReal.ofReal (t * S')) +
        ENNReal.ofReal B := h1.trans (add_le_add (h2.trans (add_le_add hmain hsalt')) hbin')
    _ = _ := by
        rw [add_right_comm, ENNReal.ofReal_add (add_nonneg (by positivity) hB0) hS0,
          ENNReal.ofReal_add (by positivity) hB0]

/-- `Adv ≤ t · 2^-κ` gives the success ratio `Adv/t ≤ 2^-κ`. -/
lemma ratio_le {a : ℝ≥0∞} {t X κ : ℝ} (ha : a ≤ ENNReal.ofReal X)
    (hX : X ≤ t * (2 : ℝ) ^ (-κ)) : a / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-κ)) := by
  refine ENNReal.div_le_of_le_mul (ha.trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Table 3, Falcon⁺-512 with `Q_s = 2^64`: 113 bits.** Assumptions, all explicit:
* `t ≥ Q_s + Q_H` is the running time of `A` (at most `Q_s = 2^64` signing and `Q_H` hash
  queries), and the R-ISIS adversary `B` built from `A` has `Adv ≤ t · 2^-120` (120 bits of
  R-ISIS, from the lattice estimator);
* `ε = (2^64 · 128)^{-1/2}`; Corollaries 1 and 2 at every order `a ≥ 2` (`hrp`, `hru`);
  Lemmas 7, 2 and 5 (`hP`, `hL2`, `hL5`) for Lemma 12;
* salts of `k = 320` bits.
Lemma 11 is applied with the orders of Corollaries 3 and 4, `a_p = 72.96` and `a_u = 71.73`, and
`C_s = 2^64 + 2^50` (Lemma 12). Then `Adv^{UF-CMA}/t ≤ 2^-113`. -/
theorem table3_512_64 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    S.advUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 64 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (lemma12_binom512 hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 128) (by
    calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
      _ ≤ 2 ^ (4498 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (2 : ℝ) ^ (-(254 : ℝ)) := by
    have e : ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) = 2 ^ 64 + 2 ^ 50 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt_512 hQH ht
  obtain ⟨-, -, hru2⟩ := S.rU_mem (by norm_num) (hru (7173 / 100) (by norm_num))
  -- Corollary 3 at `x = t · 2^-120`, and the proof of Corollary 4 (loss `≤ 3.25`) at
  -- `x = t · 2^-116.5`
  have h := S.table3_bound A (2 ^ 64 + 2 ^ 50) (2 ^ 64) QH ht1 hA (fun a ha => S.rU_fin hru ha)
    (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.cor3 hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (233 / 2 : ℝ) ≤ 120 - 35 / 10)
    (fun p hp hh => cor_bits (2 ^ 64 + 2 ^ 50) (fun a => (S.rU a).toReal)
      (fun a ha => (S.rU_fin hru ha).2) (by norm_num) hru2 (by norm_num)
      (le_mul_of_one_le_left (by positivity) ht1) hp hh (cor4_loss hε0.le hε71))
  clear hbin hru hrp
  refine ratio_le h ?_
  -- `2^-113.25 + 2^-128 + 2^-254 ≤ 2^-113`
  have h04 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 85 / 100 := by
    rw [show (85 / 100 : ℝ) = 1 - 15 / 100 by norm_num, Real.rpow_le_iff_le_log two_pos
      (by norm_num)]
    have h := le_log_one_sub (y := 15 / 100) (by norm_num) (by norm_num) 6
    have h2 := Real.log_two_gt_d9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    nlinarith
  have e113 : (2 : ℝ) ^ (-(113 : ℝ)) = 1 / 2 ^ 113 := by rw [rpow_neg two_pos.le]; norm_num
  have e1 : (2 : ℝ) ^ (-(233 / 2 - 325 / 100 : ℝ)) ≤ 85 / 100 * (1 / 2 ^ 113) := by
    rw [show (-(233 / 2 - 325 / 100 : ℝ)) = -113 + -(1 / 4) by norm_num, rpow_add two_pos,
      show (-113 : ℝ) = -(113 : ℝ) by norm_num, e113, mul_comm]
    exact mul_le_mul_of_nonneg_right h04 (by positivity)
  have e2 : (2 : ℝ) ^ (-(128 : ℝ)) ≤ t * (1 / 2 ^ 128) := by
    rw [show (2 : ℝ) ^ (-(128 : ℝ)) = 1 / 2 ^ 128 by rw [rpow_neg two_pos.le]; norm_num]
    exact le_mul_of_one_le_left (by positivity) ht1
  have e3 : (2 : ℝ) ^ (-(254 : ℝ)) = 1 / 2 ^ 254 := by rw [rpow_neg two_pos.le]; norm_num
  have key : (85 / 100 * (1 / 2 ^ 113) + 1 / 2 ^ 128 + 1 / 2 ^ 254 : ℝ) ≤ 1 / 2 ^ 113 := by
    norm_num
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [e3, e113]
  nlinarith [mul_le_mul_of_nonneg_left e1 ht0, mul_le_mul_of_nonneg_left key ht0]

/-- **Table 3, Falcon⁺-512 with `Q_s = 2^58`: 119 bits.** As `table3_512_64`, with
`Q_s = 2^58`, `C_s = 2^58 + 2^44` and the orders `a_p = 583.67`, `a_u = 582.46`; the losses at
these orders are at most `0.42` bits each (`table3_512_58_loss_p`, `table3_512_58_loss_u`).
Then `Adv^{UF-CMA}/t ≤ 2^-119`. -/
theorem table3_512_58 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    S.advUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(119 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 58 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (table3_512_58_binom hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 128) (by
    calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
      _ ≤ 2 ^ (3898 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (2 : ℝ) ^ (-(260 : ℝ)) := by
    have e : ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) = 2 ^ 58 + 2 ^ 44 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt (by norm_num) (by norm_num) (by norm_num) hQH ht
      (by rw [logb_four_mul]; norm_num)
  obtain ⟨-, -, hru2⟩ := S.rU_mem (by norm_num) (hru (58246 / 100) (by norm_num))
  -- the column's preimage-sampler loss (`≤ 0.5`) at `x = t · 2^-120`, and its uniformity loss
  -- (`≤ 0.42`) at `x = t · 2^-119.5`
  have h := S.table3_bound A (2 ^ 58 + 2 ^ 44) (2 ^ 58) QH ht1 hA (fun a ha => S.rU_fin hru ha)
    (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.table3_512_58_bits_p hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (239 / 2 : ℝ) ≤ 120 - 1 / 2)
    (fun p hp hh => cor_bits (2 ^ 58 + 2 ^ 44) (fun a => (S.rU a).toReal)
      (fun a ha => (S.rU_fin hru ha).2) (by norm_num) hru2 (by norm_num)
      (le_mul_of_one_le_left (by positivity) ht1) hp hh (table3_512_58_loss_u hε0.le hε71))
  clear hbin hru hrp
  refine ratio_le h ?_
  -- `2^-119.08 + 2^-128 + 2^-260 ≤ 2^-119`
  have h08 : (2 : ℝ) ^ (-(8 / 100 : ℝ)) ≤ 95 / 100 := by
    rw [show (95 / 100 : ℝ) = 1 - 5 / 100 by norm_num, Real.rpow_le_iff_le_log two_pos
      (by norm_num)]
    have h := le_log_one_sub (y := 5 / 100) (by norm_num) (by norm_num) 4
    have h2 := Real.log_two_gt_d9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    nlinarith
  have e119 : (2 : ℝ) ^ (-(119 : ℝ)) = 1 / 2 ^ 119 := by rw [rpow_neg two_pos.le]; norm_num
  have e1 : (2 : ℝ) ^ (-(239 / 2 - 42 / 100 : ℝ)) ≤ 95 / 100 * (1 / 2 ^ 119) := by
    rw [show (-(239 / 2 - 42 / 100 : ℝ)) = -119 + -(8 / 100) by norm_num, rpow_add two_pos,
      show (-119 : ℝ) = -(119 : ℝ) by norm_num, e119, mul_comm]
    exact mul_le_mul_of_nonneg_right h08 (by positivity)
  have e2 : (2 : ℝ) ^ (-(128 : ℝ)) ≤ t * (1 / 2 ^ 128) := by
    rw [show (2 : ℝ) ^ (-(128 : ℝ)) = 1 / 2 ^ 128 by rw [rpow_neg two_pos.le]; norm_num]
    exact le_mul_of_one_le_left (by positivity) ht1
  have e3 : (2 : ℝ) ^ (-(260 : ℝ)) = 1 / 2 ^ 119 * (1 / 2 ^ 141) := by
    rw [show (-(260 : ℝ)) = -(119 : ℝ) + -(141 : ℝ) by norm_num, rpow_add two_pos, e119,
      rpow_neg two_pos.le]
    norm_num
  have e2' : t * (1 / 2 ^ 128) = t * (1 / 2 ^ 119 * (1 / 2 ^ 9)) := by norm_num
  have key : (95 / 100 + 1 / 2 ^ 9 + 1 / 2 ^ 141 : ℝ) ≤ 1 := by norm_num
  have ht0 : (0 : ℝ) ≤ t * (1 / 2 ^ 119) := mul_nonneg (by linarith) (by positivity)
  rw [e3, e119]
  nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : (0 : ℝ) ≤ t),
    mul_le_mul_of_nonneg_left key ht0]

/-- **Table 3, Falcon⁺-1024 with `Q_s = 2^64`: 256 bits (270 for the computational term).**
Assumptions as in `table3_512_64`, with `ε = (2^64 · 256)^{-1/2}`, `n = 1024`, an R-ISIS
advantage `≤ t · 2^-278`, `C_s = 2^64 + 2^36` and the orders `a_p = 157.05`, `a_u = 155.92` of
Corollaries 5 and 6. Then `Adv^{UF-CMA}/t ≤ 2^-255.99`: 256 bits up to a loss of less than a bit,
the limit set by the salt term (`sec54_limit_1024`). The computational term alone gives 270 bits
(`table3_1024_64_comp`). -/
theorem table3_1024_64 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 1024)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    S.advUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(25599 / 100 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hε72 : ε ^ 2 ≤ 1 / 2 ^ 72 := hε2.trans_le (by norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 64 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p1024 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (lemma12_binom1024 hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 300) (by
    calc (300 : ℝ) ≤ 2 ^ (9 : ℝ) := by norm_num
      _ ≤ 2 ^ (3289 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (1 + 2 ^ (-(28 : ℝ))) ^ 2 * (2 : ℝ) ^ (-(256 : ℝ)) := by
    have e : ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) = 2 ^ 64 + 2 ^ 36 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt_1024 hQH ht
  -- Corollaries 5 and 6 at `x = t · 2^-278` and `x = t · 2^-274`
  have h := S.table3_bound A (2 ^ 64 + 2 ^ 36) (2 ^ 64) QH ht1 hA (fun a ha => S.rU_fin hru ha)
    (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.cor5 hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (274 : ℝ) ≤ 278 - 4)
    ((S.cor6 hε hru).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
  clear hbin hru hrp
  refine ratio_le h ?_
  -- `2^-270 + 2^-300 + (1 + 2^-28)² 2^-256 ≤ (1 + 2^-13) 2^-256 ≤ 2^-255.99`
  have h001 : 1 + 1 / 2 ^ 13 ≤ (2 : ℝ) ^ (1 / 100 : ℝ) := by
    rw [rpow_def_of_pos two_pos]
    have := add_one_le_exp (log 2 * (1 / 100))
    have h2 := log_two_gt_d9
    nlinarith
  have e256 : (2 : ℝ) ^ (-(256 : ℝ)) = 1 / 2 ^ 256 := by rw [rpow_neg two_pos.le]; norm_num
  have e1 : (2 : ℝ) ^ (-(25599 / 100 : ℝ)) = 1 / 2 ^ 256 * 2 ^ (1 / 100 : ℝ) := by
    rw [show (-(25599 / 100 : ℝ)) = -(256 : ℝ) + 1 / 100 by norm_num, rpow_add two_pos, e256]
  have e270 : (2 : ℝ) ^ (-(274 - 4 : ℝ)) = 1 / 2 ^ 256 * (1 / 2 ^ 14) := by
    rw [show (-(274 - 4 : ℝ)) = -(256 : ℝ) + -(14 : ℝ) by norm_num, rpow_add two_pos, e256,
      rpow_neg two_pos.le]
    norm_num
  have e2 : (2 : ℝ) ^ (-(300 : ℝ)) ≤ t * (1 / 2 ^ 256 * (1 / 2 ^ 44)) := by
    rw [show (-(300 : ℝ)) = -(256 : ℝ) + -(44 : ℝ) by norm_num, rpow_add two_pos, e256,
      show (2 : ℝ) ^ (-(44 : ℝ)) = 1 / 2 ^ 44 by rw [rpow_neg two_pos.le]; norm_num]
    exact le_mul_of_one_le_left (by positivity) ht1
  have e28 : (2 : ℝ) ^ (-(28 : ℝ)) = 1 / 2 ^ 28 := by rw [rpow_neg two_pos.le]; norm_num
  have key : (1 / 2 ^ 14 + 1 / 2 ^ 44 + (1 + 1 / 2 ^ 28) ^ 2 : ℝ) ≤ 1 + 1 / 2 ^ 13 := by norm_num
  have ht0 : (0 : ℝ) ≤ t * (1 / 2 ^ 256) := mul_nonneg (by linarith) (by positivity)
  rw [e1, e270, e28, e256]
  nlinarith [mul_le_mul_of_nonneg_left (key.trans h001) ht0]

/-- **Table 3, Falcon⁺-1024 with `Q_s = 2^64`, the computational term: 270 bits.** With
Corollaries 2 and 1 at every order `a ≥ 2`, `C_s = 2^64 + 2^36`, `ε = (2^64 · 256)^{-1/2}`, an
adversary with at most `Q_s = 2^64` signing queries and an R-ISIS advantage `≤ t · 2^-278`
(`t ≥ 1`), the main term of Theorem 1, `Pr[G₂ ⇒ 1]`, is at most `t · 2^-270` for every cap `L`
(Corollaries 5 and 6, `table3_main`). -/
theorem table3_1024_64_comp (A : Adversary PK M Salt C T) (QH L : ℕ) {ε t : ℝ}
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (ht : 1 ≤ t) (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 64 + 2 ^ 36) L) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    (Thm1.game2 S A (2 ^ 64 + 2 ^ 36) L).toOuterMeasure
        {x | S.Win x ∧ St.Alive (2 ^ 64 + 2 ^ 36) x.2.2} ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(270 : ℝ))) := by
  refine (S.table3_main A (2 ^ 64 + 2 ^ 36) (2 ^ 64) QH L (by linarith) hA
    (fun a ha => S.rU_fin hru ha) (fun a ha => S.rP_fin hrp ha) hISIS
    ((S.cor5 hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht))
    (by norm_num : (274 : ℝ) ≤ 278 - 4)
    ((S.cor6 hε hru).2.2 _ (le_mul_of_one_le_left (by positivity) ht))).trans_eq ?_
  norm_num

end Scheme

end Falcon
