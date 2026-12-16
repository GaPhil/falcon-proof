import FalconProof.Sampler.GaussZ
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Poisson summation for the one-dimensional Gaussian over `ℤ`, and products over `ℤ^ι`

* `rho1_dual`: `ρ_{1/(2πs)}(k) = exp(-2π²s²k²)`.
* `rhoZ_eq_poisson`: for `s > 0` and `c ∈ ℝ`,
  `ρ_{s,c}(ℤ) = √(2π) s · ∑_{k ∈ ℤ} ρ_{1/(2πs)}(k) cos(2πkc)`,
  from Mathlib's Poisson summation formula for Gaussians (`Complex.tsum_exp_neg_quadratic`).
* `hasSum_pi_prod`: `∑_{x ∈ ℤ^ι} ∏ᵢ fᵢ(xᵢ) = ∏ᵢ ∑_{j ∈ ℤ} fᵢ(j)` for nonnegative summable `fᵢ`.
-/

open Real Finset

noncomputable section

namespace Falcon

/-! ### The dual Gaussian weight -/

/-- `ρ_{1/(2πs)}(k) = exp(-2π²s²k²)` (also for `s = 0`, where both sides are `1`). -/
lemma rho1_dual (s : ℝ) (k : ℤ) :
    rho1 (1 / (2 * π * s)) k = exp (-(2 * π ^ 2 * s ^ 2) * (k : ℝ) ^ 2) := by
  unfold rho1
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · congr 1
    have := pi_pos.ne'
    field_simp

lemma summable_rho1_dual {s : ℝ} (hs : 0 < s) : Summable (rho1 (1 / (2 * π * s))) :=
  summable_rho1 (by positivity)

/-- `ρ_{1/(2πs)}(0) = 1`. -/
lemma rho1_zero (s : ℝ) : rho1 s 0 = 1 := by simp [rho1]

/-! ### Poisson summation over `ℤ` -/

/-- **Poisson summation for `ρ_{s,c}` over `ℤ`.**
`ρ_{s,c}(ℤ) = √(2π) s · ∑_{k ∈ ℤ} ρ_{1/(2πs)}(k) cos(2πkc)`. -/
theorem rhoZ_eq_poisson {s : ℝ} (hs : 0 < s) (c : ℝ) :
    rhoZ s c = √(2 * π) * s *
      ∑' k : ℤ, rho1 (1 / (2 * π * s)) k * cos (2 * π * k * c) := by
  have hpi := pi_pos
  set ar : ℝ := 1 / (2 * π * s ^ 2) with har
  have har0 : 0 < ar := by positivity
  set a : ℂ := (ar : ℂ)
  set b : ℂ := ((c / (2 * π * s ^ 2) : ℝ) : ℂ)
  have ha : 0 < a.re := by simpa [a] using har0
  have h := Complex.tsum_exp_neg_quadratic ha b
  set E : ℝ := exp (c ^ 2 / (2 * s ^ 2)) with hE
  have hE0 : 0 < E := exp_pos _
  -- the left-hand side
  have hL : ∀ n : ℤ, Complex.exp (-π * a * n ^ 2 + 2 * π * b * n) =
      ((rhoC s c n * E : ℝ) : ℂ) := by
    intro n
    rw [rhoC, hE, ← Real.exp_add, Complex.ofReal_exp]
    congr 1
    simp only [a, b, har]
    push_cast
    field_simp
    ring
  have hLsum : (∑' n : ℤ, Complex.exp (-π * a * n ^ 2 + 2 * π * b * n)) =
      ((rhoZ s c * E : ℝ) : ℂ) := by
    simp_rw [hL]
    rw [← Complex.ofReal_tsum, rhoZ, tsum_mul_right]
  -- the right-hand side
  set f : ℤ → ℂ := fun n => Complex.exp (-π / a * (n + Complex.I * b) ^ 2)
  have hR : ∀ n : ℤ, f n = ((E * rho1 (1 / (2 * π * s)) n : ℝ) : ℂ) *
      Complex.exp ((-(2 * π * n * c) : ℝ) * Complex.I) := by
    intro n
    simp only [f]
    rw [rho1_dual, hE, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hsq : ((n : ℂ) + Complex.I * b) ^ 2 = (n : ℂ) ^ 2 + 2 * Complex.I * b * n - b ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsq]
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp only [a, b, har]
    push_cast
    field_simp
    ring
  have hRre : ∀ n : ℤ, (f n).re = E * (rho1 (1 / (2 * π * s)) n * cos (2 * π * n * c)) := by
    intro n
    rw [hR, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg]
    ring
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    refine ((summable_rho1_dual hs).mul_left E).congr fun n => ?_
    rw [hR, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (mul_pos hE0 (rho1_pos _ _))]
  -- `a^(1/2) = 1/(√(2π) s)`
  have hsq : a ^ (1 / 2 : ℂ) = ((1 / (√(2 * π) * s) : ℝ) : ℂ) := by
    simp only [a]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow har0.le, ← Real.sqrt_eq_rpow, har]
    congr 1
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_mul' _ (by positivity),
      Real.sqrt_sq hs.le]
  have hre := congrArg Complex.re h
  rw [hLsum, hsq, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.re_tsum hfs] at hre
  simp_rw [hRre] at hre
  rw [tsum_mul_left, one_div_one_div] at hre
  have : rhoZ s c * E = (√(2 * π) * s * ∑' k : ℤ, rho1 (1 / (2 * π * s)) k *
      cos (2 * π * k * c)) * E := by
    rw [hre]; ring
  exact mul_right_cancel₀ hE0.ne' this

/-! ### Products of sums over `ℤ^ι` -/

/-- `∑_{x ∈ ℤ^m} ∏ᵢ fᵢ(xᵢ) = ∏ᵢ ∑_{j ∈ ℤ} fᵢ(j)` for nonnegative summable `fᵢ`, with summability. -/
lemma hasSum_pi_prod_fin : ∀ (m : ℕ) (f : Fin m → ℤ → ℝ), (∀ i j, 0 ≤ f i j) →
    (∀ i, Summable (f i)) → HasSum (fun x : Fin m → ℤ => ∏ i, f i (x i)) (∏ i, ∑' j, f i j)
  | 0, f, _, _ => by
    simp only [univ_eq_empty, prod_empty]
    exact hasSum_single (f := fun _ : Fin 0 → ℤ => (1 : ℝ)) (Fin.elim0 : Fin 0 → ℤ)
      (fun b hb => absurd (Subsingleton.elim b _) hb)
  | m + 1, f, h0, hs => by
    have ih := hasSum_pi_prod_fin m (fun i => f i.succ) (fun i j => h0 _ _) (fun i => hs _)
    have hf0 : Summable fun x => ‖f 0 x‖ :=
      (hs 0).congr fun x => (Real.norm_of_nonneg (h0 0 x)).symm
    have hg : Summable fun x : Fin m → ℤ => ‖∏ i, f i.succ (x i)‖ :=
      ih.summable.congr fun x =>
        (Real.norm_of_nonneg (prod_nonneg fun i _ => h0 _ _)).symm
    have hprod := tsum_mul_tsum_of_summable_norm hf0 hg
    have hsum := summable_mul_of_summable_norm hf0 hg
    rw [Fin.prod_univ_succ, ih.tsum_eq.symm, hprod]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).hasSum_iff]
    convert hsum.hasSum using 1
    funext p
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- `∑_{x ∈ ℤ^ι} ∏ᵢ fᵢ(xᵢ) = ∏ᵢ ∑_{j ∈ ℤ} fᵢ(j)` for nonnegative summable `fᵢ`. -/
theorem hasSum_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℤ → ℝ) (h0 : ∀ i j, 0 ≤ f i j)
    (hs : ∀ i, Summable (f i)) :
    HasSum (fun x : ι → ℤ => ∏ i, f i (x i)) (∏ i, ∑' j, f i j) := by
  set e := Fintype.equivFin ι
  have h := hasSum_pi_prod_fin (Fintype.card ι) (fun i => f (e.symm i)) (fun _ _ => h0 _ _)
    (fun _ => hs _)
  rw [← (e.arrowCongr (Equiv.refl ℤ)).symm.hasSum_iff]
  have hp : ∏ i, ∑' j, f (e.symm i) j = ∏ i, ∑' j, f i j :=
    Fintype.prod_equiv e.symm _ _ fun _ => rfl
  rw [← hp]
  refine h.congr_fun fun x => ?_
  simp only [Function.comp_apply]
  exact Fintype.prod_equiv e _ _ fun i => by simp [Equiv.arrowCongr_apply]

end Falcon
