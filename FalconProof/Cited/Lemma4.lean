import FalconProof.Cited.Smoothing

/-!
# Lemma 4: an upper bound on the smoothing parameter of `ℤ^{2n}` (special case of [MR07, Lem. 3.3])

For every `ε ∈ (0,1)`, `η_ε(ℤ^{2n}) ≤ (1/π) √(ln(4n(1+1/ε))/2)`.

Proof (direct, for `ℤ^N`): with `q = exp(-2π²s²)`,
`ρ_{1/(2πs)}(ℤ^N ∖ {0}) = θ(s)^N - 1 ≤ ((1+q)/(1-q))^N - 1`, since `exp(-2π²s²k²) ≤ q^|k|`. At
`s₀ = (1/π) √(ln(2N(1+1/ε))/2)` we have `q = ε/(2N(1+ε))`, and
`((1+q)/(1-q))^N ≤ exp(2Nq/(1-q)) ≤ exp(2ε/(2+ε)) ≤ 1 + ε` (`dualMass_at_bound_le`).
-/

open Real

noncomputable section

namespace Falcon

/-- Lemma 4 for `ℤ^ι` with `N = |ι|`: `η_ε(ℤ^ι) ≤ (1/π) √(ln(2N(1+1/ε))/2)` for `ε > 0`. -/
theorem smoothingZn_le_bound (ι : Type*) [Fintype ι] {ε : ℝ} (hε : 0 < ε) :
    smoothingZn ι ε ≤ 1 / π * √(log (2 * Fintype.card ι * (1 + 1 / ε)) / 2) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h1
  · -- `ℤ^0`: every `s > 0` is admissible, so `η = 0`
    rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, log_zero, zero_div, Real.sqrt_zero, mul_zero]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add, smoothingZn_le_iff hε hδ, dualMass_eq hδ, h0, pow_zero, sub_self]
    exact hε.le
  · obtain ⟨hs₀, hd⟩ := dualMass_at_bound_le (ι := ι) h1 hε
    exact (smoothingZn_le_iff hε hs₀).2 hd

/-- **Lemma 4 (special case of [MR07, Lem. 3.3]).** For every `ε ∈ (0,1)`,
`η_ε(ℤ^{2n}) ≤ (1/π) · √(ln(4n(1+1/ε))/2)`. -/
theorem lemma4 (n : ℕ) {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1) :
    smoothingZn (Fin (2 * n)) ε ≤ 1 / π * √(log (4 * n * (1 + 1 / ε)) / 2) := by
  have h := smoothingZn_le_bound (Fin (2 * n)) hε
  rwa [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
    show (2 : ℝ) * 2 = 4 by norm_num] at h

end Falcon
