import FalconProof.Cited.Smoothing

/-!
# [MR04, Lemma 4.4] for `ℤ`

For `s ≥ η_ε(ℤ)` and every centre `c ∈ ℝ`,
`ρ_{s,c}(ℤ) ∈ [(1-ε)/(1+ε), 1] · ρ_s(ℤ)`.

Proof (the standard one): by Poisson summation (`rhoZ_eq_poisson`),
`ρ_{s,c}(ℤ) = √(2π) s · ∑_k ρ_{1/(2πs)}(k) cos(2πkc)`. With `θ = ρ_{1/(2πs)}(ℤ) = 1 + δ` and
`δ = ρ_{1/(2πs)}(ℤ ∖ {0})`, the sum lies in `[1 - δ, 1 + δ] = [2 - θ, θ]`, and `ρ_s(ℤ) = √(2π) s θ`.
So `ρ_{s,c}(ℤ) ≤ ρ_s(ℤ)` for every `s > 0`, and
`ρ_{s,c}(ℤ) ≥ (1-δ)/(1+δ) · ρ_s(ℤ) ≥ (1-ε)/(1+ε) · ρ_s(ℤ)` when `δ ≤ ε`.

* `mr04_lemma44`: [MR04, Lemma 4.4] for `ℤ`, with `η_ε(ℤ) = smoothingZn (Fin 1) ε`.
* `lemma20_hη`: `η_{ε/n}(ℤ) ≤ η_ε(ℤⁿ)`, in the form: `s ≥ η_ε(ℤⁿ)` implies `s ≥ η_{ε/n}(ℤ)`
  (a step in the proofs of Lemmas 7 and 20).
-/

open Real Finset

noncomputable section

namespace Falcon

/-- The Fourier side `∑_k ρ_{1/(2πs)}(k) cos(2πkc)` of the Poisson formula. -/
def fourierZ (s c : ℝ) : ℝ := ∑' k : ℤ, rho1 (1 / (2 * π * s)) k * cos (2 * π * k * c)

lemma summable_fourierZ {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable fun k : ℤ => rho1 (1 / (2 * π * s)) k * cos (2 * π * k * c) :=
  Summable.of_norm_bounded (summable_rho1_dual hs) fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rho1_pos _ _)]
    exact mul_le_of_le_one_right (rho1_pos _ _).le (abs_cos_le_one _)

/-- `2 - θ(s) ≤ ∑_k ρ_{1/(2πs)}(k) cos(2πkc) ≤ θ(s)`. -/
lemma fourierZ_bounds {s : ℝ} (hs : 0 < s) (c : ℝ) :
    2 - thetaZ s ≤ fourierZ s c ∧ fourierZ s c ≤ thetaZ s := by
  have hS := summable_rho1_dual hs
  have hF := summable_fourierZ hs c
  constructor
  · -- `θ - F = ∑ ρ'(k)(1 - cos) ≤ ∑_{k ≠ 0} 2ρ'(k) = 2(θ - 1)`
    have hsplit := hS.tsum_eq_add_tsum_ite 0
    rw [rho1_zero] at hsplit
    have hS' : Summable fun k : ℤ => if k = 0 then 0 else rho1 (1 / (2 * π * s)) k :=
      hS.of_nonneg_of_le (fun k => by split_ifs <;> simp [(rho1_pos _ k).le])
        (fun k => by split_ifs <;> simp [(rho1_pos _ k).le])
    have hle : ∑' k : ℤ, (rho1 (1 / (2 * π * s)) k - rho1 (1 / (2 * π * s)) k *
        cos (2 * π * k * c)) ≤ ∑' k : ℤ, 2 * (if k = 0 then 0 else rho1 (1 / (2 * π * s)) k) := by
      refine (hS.sub hF).tsum_le_tsum (fun k => ?_) (hS'.mul_left 2)
      split_ifs with hk
      · simp [hk]
      · have := neg_one_le_cos (2 * π * k * c)
        have := rho1_pos (1 / (2 * π * s)) k
        nlinarith
    rw [hS.tsum_sub hF, tsum_mul_left] at hle
    unfold fourierZ
    unfold thetaZ
    linarith
  · refine hF.tsum_le_tsum (fun k => ?_) hS
    exact mul_le_of_le_one_right (rho1_pos _ _).le (cos_le_one _)

lemma fourierZ_zero {s : ℝ} : fourierZ s 0 = thetaZ s := by
  simp [fourierZ, thetaZ]

/-- `ρ_s(ℤ) = √(2π) s θ(s)`. -/
lemma rhoZ_zero_eq {s : ℝ} (hs : 0 < s) : rhoZ s 0 = √(2 * π) * s * thetaZ s := by
  rw [rhoZ_eq_poisson hs, ← fourierZ, fourierZ_zero]

/-- `ρ_{s,c}(ℤ) ≤ ρ_s(ℤ)` for every `s > 0` and `c ∈ ℝ`. -/
lemma rhoZ_le_rhoZ_zero {s : ℝ} (hs : 0 < s) (c : ℝ) : rhoZ s c ≤ rhoZ s 0 := by
  rw [rhoZ_zero_eq hs, rhoZ_eq_poisson hs, ← fourierZ]
  exact mul_le_mul_of_nonneg_left (fourierZ_bounds hs c).2 (by positivity)

/-- **[MR04, Lemma 4.4] for `ℤ`**, with `η_ε(ℤ) = smoothingZn (Fin 1) ε`: for `ε > 0`, `s > 0`
with `s ≥ η_ε(ℤ)` and every centre `c`, `ρ_{s,c}(ℤ) ∈ [(1-ε)/(1+ε), 1] · ρ_s(ℤ)`. -/
theorem mr04_lemma44 {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hη : smoothingZn (Fin 1) ε ≤ s)
    (c : ℝ) : (1 - ε) / (1 + ε) * rhoZ s 0 ≤ rhoZ s c ∧ rhoZ s c ≤ rhoZ s 0 := by
  refine ⟨?_, rhoZ_le_rhoZ_zero hs c⟩
  have hδ := (smoothingZn_le_iff hε hs).1 hη
  have hθ : thetaZ s ≤ 1 + ε := by rw [thetaZ_eq_one_add hs]; linarith
  have hK : 0 < √(2 * π) * s := by positivity
  rw [rhoZ_zero_eq hs, rhoZ_eq_poisson hs, ← fourierZ]
  have hF := (fourierZ_bounds hs c).1
  -- `(1-ε)/(1+ε) · θ ≤ 2 - θ` since `θ ≤ 1 + ε`
  have key : (1 - ε) / (1 + ε) * thetaZ s ≤ 2 - thetaZ s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc (1 - ε) / (1 + ε) * (√(2 * π) * s * thetaZ s)
      = √(2 * π) * s * ((1 - ε) / (1 + ε) * thetaZ s) := by ring
    _ ≤ √(2 * π) * s * fourierZ s c :=
        mul_le_mul_of_nonneg_left (key.trans hF) hK.le

/-- **The step `η_ε(ℤⁿ) ≥ η_{ε/n}(ℤ)` of the proofs of Lemmas 7 and 20**: for `n ≥ 1`, every
`s > 0` with `s ≥ η_ε(ℤⁿ)` has `s ≥ η_{ε/n}(ℤ)`. Indeed
`ρ_{1/(2πs)}(ℤⁿ ∖ {0}) = (1+δ)ⁿ - 1 ≥ nδ` with `δ = ρ_{1/(2πs)}(ℤ ∖ {0})`. -/
theorem lemma20_hη {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ s, 0 < s → smoothingZn (Fin n) ε ≤ s → smoothingZn (Fin 1) (ε / n) ≤ s := by
  intro s hs hη
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [smoothingZn_le_iff (div_pos hε hn') hs]
  have h := (smoothingZn_le_iff hε hs).1 hη
  rw [dualMass_eq hs, Fintype.card_fin] at h
  rw [le_div_iff₀ hn', dualMass_eq hs, Fintype.card_fin, pow_one]
  have hb := one_add_mul_le_pow (a := thetaZ s - 1) (by linarith [one_le_thetaZ hs]) n
  rw [add_sub_cancel] at hb
  nlinarith

end Falcon
