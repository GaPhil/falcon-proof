import FalconProof.Game.Oracle

/-!
# Compositional lemmas for oracle implementations

* `pmf_pow_div_self`: `P(x)^a / P(x)^(a-1) = P(x)`.
* `bind_agree`: agreement on "alive" outcomes is preserved by `bind` (used for the
  identical-until-dead steps).
* `absDiff`: the distance `|Pr[G_i ⇒ 1] - Pr[G_j ⇒ 1]|` of two game probabilities.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {β γ ι : Type}

lemma pmf_pow_div_self {a : ℝ} (ha : 1 < a) (P : PMF β) (x : β) :
    P x ^ a / P x ^ (a - 1) = P x := by
  rcases eq_or_ne (P x) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < a)]
  · rw [← ENNReal.rpow_sub _ _ h0 (P.apply_ne_top x)]
    simp

/-- **Agreement on alive outcomes is preserved by `bind`.** -/
theorem bind_agree (P P' : PMF β) (k k' : β → PMF γ) (A : β → Prop) (A' : γ → Prop)
    (hP : ∀ y, A y → P y = P' y) (hk : ∀ y x, A y → A' x → k y x = k' y x)
    (hd : ∀ y x, ¬ A y → A' x → k y x = 0) (hd' : ∀ y x, ¬ A y → A' x → k' y x = 0) :
    ∀ x, A' x → (P.bind k) x = (P'.bind k') x := by
  intro x hx
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : A y
  · rw [hP y hy, hk y x hy hx]
  · rw [hd y x hy hx, hd' y x hy hx, mul_zero, mul_zero]

/-- `|x - y|` for probabilities in `ℝ≥0∞`: `max (x - y) (y - x)` with truncated subtraction.
The paper's `|Pr[G_i ⇒ 1] - Pr[G_j ⇒ 1]|` is `absDiff Pr[G_i ⇒ 1] Pr[G_j ⇒ 1]`. -/
def absDiff (x y : ℝ≥0∞) : ℝ≥0∞ := max (x - y) (y - x)

/-- `|x - y| ≤ ε` if and only if `x ≤ y + ε` and `y ≤ x + ε`. -/
lemma absDiff_le_iff {x y ε : ℝ≥0∞} : absDiff x y ≤ ε ↔ x ≤ y + ε ∧ y ≤ x + ε := by
  rw [absDiff, max_le_iff, tsub_le_iff_right, tsub_le_iff_right, add_comm ε, add_comm ε]

lemma absDiff_comm (x y : ℝ≥0∞) : absDiff x y = absDiff y x := max_comm _ _

/-- For finite `x` and `y`, `absDiff x y` is the absolute value of the difference of the real
numbers. -/
lemma toReal_absDiff {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    (absDiff x y).toReal = |x.toReal - y.toReal| := by
  rcases le_total x y with h | h
  · rw [absDiff, tsub_eq_zero_of_le h, max_eq_right zero_le, ENNReal.toReal_sub_of_le h hy,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((ENNReal.toReal_le_toReal hx hy).2 h))]
  · rw [absDiff, tsub_eq_zero_of_le h, max_eq_left zero_le, ENNReal.toReal_sub_of_le h hx,
      abs_of_nonneg (sub_nonneg.2 ((ENNReal.toReal_le_toReal hy hx).2 h))]

end Falcon
