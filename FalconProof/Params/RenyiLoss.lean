import FalconProof.Renyi.RelErr
import FalconProof.Params.Bounds

/-!
# The Rényi loss of Corollaries 3–6

The proof of Corollary 3 minimises the bit loss of Lemma 11,
`C_s log(1 + 2aε̄²) + λ/a` with `ε̄ = ε/(1-ε)`, over the order `a`:

* `loss_hasDerivAt`: its derivative is `2C_sε̄²/(ln 2 (2aε̄² + 1)) - λ/a²`;
* `loss_deriv_eq_zero_iff`: setting it to `0` gives `0 = 2a²C_sε̄² - λ ln 2 - 2aε̄²λ ln 2`;
* `eq5`: for `a > 0` the solution of this quadratic equation is equation (5), `eq5Order`;
* `loss_deriv_zero_iff`: the three steps together, the derivative vanishes exactly at `eq5Order`;
* `eq5Order_mem_of`: bounds on `eq5Order` from the sign of the quadratic at two points.

`loss_le_of` bounds the loss at a given order.
-/

open scoped ENNReal
open Real

noncomputable section

namespace Falcon

/-! ### Corollaries 3–6: the derivative, the quadratic equation and equation (5) -/

/-- **Proof of Corollary 3, the derivative.** For `a > 0` and `ε̄² = u ≥ 0`, the derivative of
`a ↦ C_s log₂(1 + 2au) + λ/a` is `2C_s u/(ln 2 (2au + 1)) - λ/a²`. -/
theorem loss_hasDerivAt (C lam : ℝ) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    HasDerivAt (fun a => C * logb 2 (1 + 2 * a * u) + lam / a)
      (2 * C * u / (log 2 * (2 * a * u + 1)) - lam / a ^ 2) a := by
  have h1 : 0 < 1 + 2 * a * u := by positivity
  have hg : HasDerivAt (fun y : ℝ => 1 + 2 * y * u) (2 * u) a := by
    simpa using (((hasDerivAt_id a).const_mul 2).mul_const u).const_add 1
  have hl : HasDerivAt (fun y : ℝ => C * (log (1 + 2 * y * u) / log 2))
      (C * (2 * u / (1 + 2 * a * u) / log 2)) a :=
    ((hg.log h1.ne').div_const (log 2)).const_mul C
  have hi : HasDerivAt (fun y : ℝ => lam * y⁻¹) (lam * (-(a ^ 2)⁻¹)) a :=
    (hasDerivAt_inv ha.ne').const_mul lam
  have hfun : (fun a => C * logb 2 (1 + 2 * a * u) + lam / a) =
      fun y => C * (log (1 + 2 * y * u) / log 2) + lam * y⁻¹ := by
    funext y; rw [logb, div_eq_mul_inv lam]
  rw [hfun]
  refine (hl.add hi).congr_deriv ?_
  have := log_pos one_lt_two
  field_simp
  ring

/-- **Proof of Corollary 3, the quadratic equation.** For `a > 0` and `u ≥ 0`, the derivative
vanishes if and only if `0 = 2a²C_s u - λ ln 2 - 2au λ ln 2`. -/
theorem loss_deriv_eq_zero_iff {C lam u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a) :
    2 * C * u / (log 2 * (2 * a * u + 1)) - lam / a ^ 2 = 0 ↔
      2 * a ^ 2 * C * u - lam * log 2 - 2 * a * u * lam * log 2 = 0 := by
  have hl := log_pos one_lt_two
  rw [sub_eq_zero, div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linear_combination h

/-- The order of equation (5),
`a = (λ ε̄² ln 4 + √(8 C_s λ ε̄² ln 2 + λ² ε̄⁴ ln² 4)) / (4 C_s ε̄²)`, with `u = ε̄²`. -/
def eq5Order (C lam u : ℝ) : ℝ :=
  (lam * u * log 4 + √(8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * log 4 ^ 2)) / (4 * C * u)

/-- `2a²Cu - λ ln 2 - 2auλ ln 2 = 2Cu (a - (B + s)/(4Cu)) (a - (B - s)/(4Cu))` for
`B = λu ln 4` and `s² = 8Cλu ln 2 + B²`. -/
lemma quad_id {C lam u s a : ℝ} (hC : 0 < C) (hu : 0 < u)
    (hs : s ^ 2 = 8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2) :
    2 * a ^ 2 * C * u - lam * log 2 - 2 * a * u * lam * log 2 =
      2 * C * u * (a - (lam * u * (2 * log 2) + s) / (4 * C * u)) *
        (a - (lam * u * (2 * log 2) - s) / (4 * C * u)) := by
  have e : 2 * C * u * (a - (lam * u * (2 * log 2) + s) / (4 * C * u)) *
      (a - (lam * u * (2 * log 2) - s) / (4 * C * u)) = 2 * a ^ 2 * C * u -
        2 * a * u * lam * log 2 + ((lam * u * (2 * log 2)) ^ 2 - s ^ 2) / (8 * C * u) := by
    field_simp
    ring
  rw [e, hs]
  field_simp
  ring

/-- The quadratic of the proof of Corollary 3 factors as `2C_s u (a - a₊)(a - a₋)`, where `a₊` is
the order of equation (5) and `a₋ < 0`. -/
lemma quad_factor {C lam u : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hu : 0 < u) :
    ∃ am : ℝ, am < 0 ∧ ∀ a : ℝ, 2 * a ^ 2 * C * u - lam * log 2 - 2 * a * u * lam * log 2 =
      2 * C * u * (a - eq5Order C lam u) * (a - am) := by
  have hl := log_pos one_lt_two
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have hD : 0 ≤ 8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2 := by positivity
  have hs := sq_sqrt hD
  have hs0 := sqrt_nonneg (8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2)
  have hB : lam * u * (2 * log 2) <
      √(8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2) := by
    have h8 : 0 < 8 * C * lam * u * log 2 := by positivity
    nlinarith [sq_nonneg (lam * u * (2 * log 2) -
      √(8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2)),
      mul_pos (mul_pos hlam hu) hl]
  refine ⟨(lam * u * (2 * log 2) -
      √(8 * C * lam * u * log 2 + lam ^ 2 * u ^ 2 * (2 * log 2) ^ 2)) / (4 * C * u),
    div_neg_of_neg_of_pos (by linarith) (by positivity), fun a => ?_⟩
  rw [quad_id hC hu hs, eq5Order, h4]

/-- **Proof of Corollary 3, equation (5).** For `a > 0` (in particular for the condition
`a > 1`), the quadratic equation `0 = 2a²C_s ε̄² - λ ln 2 - 2aε̄²λ ln 2` holds if and only if `a`
is the order of equation (5). -/
theorem eq5 {C lam u a : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hu : 0 < u) (ha : 0 < a) :
    2 * a ^ 2 * C * u - lam * log 2 - 2 * a * u * lam * log 2 = 0 ↔ a = eq5Order C lam u := by
  obtain ⟨am, ham, hf⟩ := quad_factor hC hlam hu
  rw [hf]
  have h1 : 0 < 2 * C * u := by positivity
  have h2 : 0 < a - am := by linarith
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h1.ne'
      · linarith
    · linarith
  · intro h; rw [h]; ring

/-- **Proof of Corollary 3: the order of equation (5).** For `C_s, λ > 0`, `ε̄² = u > 0` and
`a > 0`, the derivative of the loss `a ↦ C_s log₂(1 + 2au) + λ/a` vanishes at `a` if and only if
`a` is the order of equation (5): the derivative (`loss_hasDerivAt`), setting it to `0`
(`loss_deriv_eq_zero_iff`), and the solution of the quadratic equation (`eq5`). -/
theorem loss_deriv_zero_iff {C lam u a : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hu : 0 < u)
    (ha : 0 < a) :
    HasDerivAt (fun a => C * logb 2 (1 + 2 * a * u) + lam / a) 0 a ↔ a = eq5Order C lam u := by
  have hd := loss_hasDerivAt C lam hu.le ha
  rw [← eq5 hC hlam hu ha, ← loss_deriv_eq_zero_iff hu.le ha]
  exact ⟨fun h => (h.unique hd).symm, fun h => hd.congr_deriv h⟩

/-- Bounds on the order of equation (5) from the sign of the quadratic: if it is `≤ 0` at
`lo > 0` and `≥ 0` at `hi > 0`, then `lo ≤ a₊ ≤ hi`. -/
lemma eq5Order_mem {C lam u lo hi : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hu : 0 < u) (hlo : 0 < lo)
    (hhi : 0 < hi) (glo : 2 * lo ^ 2 * C * u - lam * log 2 - 2 * lo * u * lam * log 2 ≤ 0)
    (ghi : 0 ≤ 2 * hi ^ 2 * C * u - lam * log 2 - 2 * hi * u * lam * log 2) :
    lo ≤ eq5Order C lam u ∧ eq5Order C lam u ≤ hi := by
  obtain ⟨am, ham, hf⟩ := quad_factor hC hlam hu
  rw [hf] at glo ghi
  have h1 : 0 < 2 * C * u := by positivity
  constructor
  · by_contra h
    push Not at h
    have : 0 < 2 * C * u * (lo - eq5Order C lam u) * (lo - am) :=
      mul_pos (mul_pos h1 (by linarith)) (by linarith)
    linarith
  · by_contra h
    push Not at h
    have : 2 * C * u * (hi - eq5Order C lam u) * (hi - am) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 (by linarith)) (by linarith)
    linarith

/-- `eq5Order_mem` with `u ∈ [u₀, u₁]` and `ln 2 ∈ (0.6931471803, 0.6931471808)`, in the form
checked numerically for Corollaries 3–6. -/
lemma eq5Order_mem_of {C lam u u₀ u₁ lo hi : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hu₀ : 0 < u₀)
    (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁) (hlo : 0 < lo) (hhi : 0 < hi)
    (h1 : u₁ * (2 * lo ^ 2 * C) ≤ lam * 0.6931471803)
    (h2 : lam * 0.6931471808 * (1 + 2 * hi * u₁) ≤ u₀ * (2 * hi ^ 2 * C)) :
    lo ≤ eq5Order C lam u ∧ eq5Order C lam u ≤ hi := by
  have hl1 := log_two_gt_d9
  have hl2 := log_two_lt_d9
  have hu : 0 < u := hu₀.trans_le hu0
  refine eq5Order_mem hC hlam hu hlo hhi ?_ ?_
  · have : u * (2 * lo ^ 2 * C) ≤ u₁ * (2 * lo ^ 2 * C) :=
      mul_le_mul_of_nonneg_right hu1 (by positivity)
    have : 0 ≤ 2 * lo * u * lam * log 2 := by positivity
    nlinarith
  · have e1 : u₀ * (2 * hi ^ 2 * C) ≤ u * (2 * hi ^ 2 * C) :=
      mul_le_mul_of_nonneg_right hu0 (by positivity)
    have e2 : lam * log 2 * (1 + 2 * hi * u) ≤ lam * 0.6931471808 * (1 + 2 * hi * u₁) := by
      have : 1 + 2 * hi * u ≤ 1 + 2 * hi * u₁ := by nlinarith
      have : lam * log 2 ≤ lam * 0.6931471808 := mul_le_mul_of_nonneg_left hl2.le hlam.le
      exact mul_le_mul this (by linarith) (by positivity) (by positivity)
    nlinarith

/-! ### The loss at a given order -/

/-- The bit loss `C_s log₂(1 + 2aε²/(1-ε)²) + λ/a` of Lemma 11, bounded through
`log(1 + y) ≤ y`. -/
lemma loss_le_of {a ε lam ℓ : ℝ} (Cs : ℕ) (hε1 : ε < 1)
    (h : (Cs : ℝ) * (2 * a * ε ^ 2 / (1 - ε) ^ 2) ≤ (ℓ - lam / a) * log 2) (ha : 0 < a) :
    (Cs : ℝ) * logb 2 (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) + lam / a ≤ ℓ := by
  have hy : 0 ≤ 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by
    have : 0 < 1 - ε := by linarith
    positivity
  have hlog : log (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) ≤ 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by
    linarith [log_le_sub_one_of_pos (show 0 < 1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2 by linarith)]
  have h2 : (Cs : ℝ) * logb 2 (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) ≤ ℓ - lam / a := by
    rw [logb, mul_div_assoc', div_le_iff₀ (log_pos one_lt_two)]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans h
  linarith

/-- `ε²/(1-ε)² ≤ c/(1-b)²` for `ε ≤ b < 1` and `ε² ≤ c`. -/
lemma ybar_le {ε b c : ℝ} (hb : ε ≤ b) (hb1 : b < 1) (hc : ε ^ 2 ≤ c) :
    ε ^ 2 / (1 - ε) ^ 2 ≤ c / (1 - b) ^ 2 :=
  div_le_div₀ (le_trans (sq_nonneg ε) hc) hc (by nlinarith)
    (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- `ε² ≤ ε²/(1-ε)²` for `0 ≤ ε < 1`. -/
lemma sq_le_ybar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) : ε ^ 2 ≤ ε ^ 2 / (1 - ε) ^ 2 :=
  le_div_self (sq_nonneg ε) (by nlinarith) (by nlinarith)

/-- The smoothing error `ε = (2^64 · 2^m)^{-1/2}` of Lemma 12 and Corollaries 3–6:
`ε² = 2^-(64+m)` and `0 < ε`. -/
lemma eps_sq {ε : ℝ} (m : ℕ) (hε : ε = ((2 : ℝ) ^ 64 * 2 ^ m) ^ (-(1 / 2 : ℝ))) :
    0 < ε ∧ ε ^ 2 = 1 / 2 ^ (64 + m) := by
  subst hε
  refine ⟨by positivity, ?_⟩
  rw [← rpow_natCast, ← rpow_mul (by positivity), ← pow_add]
  norm_num [rpow_neg_one]

end Falcon
