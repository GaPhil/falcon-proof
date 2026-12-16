import FalconProof.Cited.PoissonZn
import FalconProof.Sampler.Klein
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Poisson summation for the Gaussian over `A ℤ^ι`

For an invertible real matrix `A`, `s > 0` and `c ∈ ℝ^ι`, with `D = (A⁻¹)ᵀ`,
`∑_{x ∈ ℤ^ι} ρ_s(Ax - c) = (√(2π) s)^n / |det A| · ∑_{m ∈ ℤ^ι} ρ_{1/(2πs)}(Dm) cos(2π⟨Dm, c⟩)`
(`poisson_gauss`), where `ρ_s(v) = exp(-‖v‖₂²/(2s²))` (`rhoR`, `Sampler/Klein.lean`) and
`n = |ι|`.

The proof applies `poisson_Zd` to `f(y) = ρ_s(Ay - c)`. Its Fourier transform at `m` is computed
by the change of variables `z = Ay` (`Measure.map_linearMap_addHaar_eq_smul_addHaar`) and the
Gaussian integral `integral_cexp_neg_sum_mul_add`. The decay hypotheses follow from
`‖Ay‖₂² ≥ λ‖y‖₂²` with `λ = 1/(1 + ∑ᵢⱼ (A⁻¹)ᵢⱼ²)` (`exists_sqn_le_mulVec`).
-/

open MeasureTheory Real Finset Matrix

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]

lemma sqn_nonneg (v : ι → ℝ) : 0 ≤ sqNorm v := sum_nonneg fun _ _ => sq_nonneg _

lemma rhoR_le_one (s : ℝ) (v : ι → ℝ) : rhoR s v ≤ 1 := by
  rw [rhoR, exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sqn_nonneg v)) (by positivity)

lemma rhoR_zero_vec (s : ℝ) : rhoR s (0 : ι → ℝ) = 1 := by simp [rhoR, sqNorm]

/-- `ρ_{1/(2πs)}(w) = exp(-2π²s²‖w‖₂²)`. -/
lemma rhoR_dual (s : ℝ) (w : ι → ℝ) :
    rhoR (1 / (2 * π * s)) w = exp (-(2 * π ^ 2 * s ^ 2) * sqNorm w) := by
  unfold rhoR
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · congr 1
    have := pi_pos.ne'
    field_simp

lemma sqn_zcast (n : ι → ℤ) : sqNorm (zcast n) = ∑ i, ((n i : ℝ)) ^ 2 := rfl

lemma rhoR_zcast (s : ℝ) (n : ι → ℤ) : rhoR s (zcast n) = rho s n := rfl

/-- `‖u - v‖₂² ≥ ‖u‖₂²/2 - ‖v‖₂²`. -/
lemma sqn_sub_ge (u v : ι → ℝ) : sqNorm u / 2 - sqNorm v ≤ sqNorm (u - v) := by
  unfold sqNorm
  rw [sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u i - 2 * v i)]

/-- `‖u + v‖₂² ≥ ‖u‖₂²/2 - ‖v‖₂²`. -/
lemma sqn_add_ge (u v : ι → ℝ) : sqNorm u / 2 - sqNorm v ≤ sqNorm (u + v) := by
  have := sqn_sub_ge u (-v)
  have e : sqNorm (-v) = sqNorm v := by simp [sqNorm]
  rwa [e, sub_neg_eq_add] at this

/-- `‖Mu‖₂² ≤ (∑ᵢⱼ Mᵢⱼ²) ‖u‖₂²` (Cauchy–Schwarz in each row). -/
lemma sqn_mulVec_le (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    sqNorm (M *ᵥ u) ≤ (∑ i, ∑ j, M i j ^ 2) * sqNorm u := by
  unfold sqNorm
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- If `N M = 1` then `λ ‖u‖₂² ≤ ‖Mu‖₂²` for some `λ > 0` (namely `λ = 1/(1 + ∑ᵢⱼ Nᵢⱼ²)`). -/
lemma exists_sqn_le_mulVec [DecidableEq ι] {M N : Matrix ι ι ℝ} (hNM : N * M = 1) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u, lam * sqNorm u ≤ sqNorm (M *ᵥ u) := by
  have hC : 0 ≤ ∑ i, ∑ j, N i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1 / (1 + ∑ i, ∑ j, N i j ^ 2), by positivity, fun u => ?_⟩
  have h := sqn_mulVec_le N (M *ᵥ u)
  rw [mulVec_mulVec, hNM, one_mulVec] at h
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  nlinarith [sqn_nonneg (M *ᵥ u)]

/-- `‖x‖₂² ≤ |ι| ‖x‖_∞²`. -/
lemma sqn_le_card_mul_norm (x : ι → ℝ) : sqNorm x ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  unfold sqNorm
  calc ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The Gaussian majorant: if `λ‖u‖₂² ≤ ‖Mu‖₂²` and `‖x‖_∞ ≤ R`, then
`ρ_t(M(x + n) - c) ≤ C · ρ_{t'}(n)` with `t' = 2t/√λ`. -/
lemma rhoR_majorant {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ u, lam * sqNorm u ≤ sqNorm (M *ᵥ u)) {t : ℝ} (ht : 0 < t) (c : ι → ℝ)
    (R : ℝ) (n : ι → ℤ) (x : ι → ℝ) (hx : ‖x‖ ≤ R) :
    rhoR t (M *ᵥ (x + zcast n) - c) ≤
      exp ((lam * (Fintype.card ι * R ^ 2) / 2 + sqNorm c) / (2 * t ^ 2)) *
        rho (2 * t / √lam) n := by
  have h1 := sqn_sub_ge (M *ᵥ (x + zcast n)) c
  have h2 := hM (x + zcast n)
  have h3 := sqn_add_ge (zcast n) x
  rw [add_comm (zcast n) x] at h3
  have h4 := sqn_le_card_mul_norm x
  have hR : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h4' : sqNorm x ≤ Fintype.card ι * R ^ 2 :=
    h4.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left h3 hlam.le
  have h6 := mul_le_mul_of_nonneg_left h4' hlam.le
  have key : lam * sqNorm (zcast n) / 4 - lam * (Fintype.card ι * R ^ 2) / 2 - sqNorm c ≤
      sqNorm (M *ᵥ (x + zcast n) - c) := by nlinarith
  rw [rhoR, rho, ← exp_add]
  refine exp_le_exp.2 ?_
  have ht2 : 0 < 2 * t ^ 2 := by positivity
  have e : -(∑ i, ((n i : ℝ)) ^ 2) / (2 * (2 * t / √lam) ^ 2) =
      -(lam * sqNorm (zcast n) / 4) / (2 * t ^ 2) := by
    rw [div_pow, sq_sqrt hlam.le, sqn_zcast]
    field_simp
    ring
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) ht2.le

lemma summable_rhoR_mulVec {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ u, lam * sqNorm u ≤ sqNorm (M *ᵥ u)) {t : ℝ} (ht : 0 < t)
    (c : ι → ℝ) : Summable fun x : ι → ℤ => rhoR t (M *ᵥ zcast x - c) := by
  refine Summable.of_nonneg_of_le (fun x => (rhoR_pos _ _).le) (fun x => ?_)
    ((summable_rho (s := 2 * t / √lam) (by positivity)).mul_left
      (exp ((lam * (Fintype.card ι * 0 ^ 2) / 2 + sqNorm c) / (2 * t ^ 2))))
  have := rhoR_majorant hlam hM ht c 0 x 0 (by simp)
  simpa [zero_add] using this

lemma continuous_rhoR (s : ℝ) : Continuous (rhoR (ι := ι) s) := by
  unfold rhoR sqNorm; fun_prop

/-- `ρ_t(My - c)` is integrable over `ℝ^ι` when `λ‖u‖₂² ≤ ‖Mu‖₂²`. -/
lemma integrable_rhoR_mulVec {M : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hM : ∀ u, lam * sqNorm u ≤ sqNorm (M *ᵥ u)) {t : ℝ} (ht : 0 < t)
    (c : ι → ℝ) : Integrable fun y : ι → ℝ => rhoR t (M *ᵥ y - c) := by
  have hg : Integrable fun y : ι → ℝ => ∏ i, exp (-(lam / (4 * t ^ 2)) * y i ^ 2) := by
    have := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
      (f := fun _ (y : ℝ) => exp (-(lam / (4 * t ^ 2)) * y ^ 2))
      (fun _ => integrable_exp_neg_mul_sq (by positivity))
    rwa [← volume_pi] at this
  refine Integrable.mono' (hg.const_mul (exp (sqNorm c / (2 * t ^ 2))))
    ((continuous_rhoR t).comp ((Continuous.matrix_mulVec continuous_const continuous_id).sub
      continuous_const)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (rhoR_pos _ _), rhoR, ← exp_sum, ← exp_add]
  refine exp_le_exp.2 ?_
  have h1 := sqn_sub_ge (M *ᵥ y) c
  have h2 := hM y
  have ht2 : 0 < 2 * t ^ 2 := by positivity
  have e : ∑ i, -(lam / (4 * t ^ 2)) * y i ^ 2 = -(lam * sqNorm y / 2) / (2 * t ^ 2) := by
    rw [sqNorm, mul_sum, sum_div, neg_div, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => by field_simp; ring
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) ht2.le

/-! ### The Fourier transform of `y ↦ ρ_s(Ay - c)` -/

section Fourier

variable [DecidableEq ι]

/-- `⟨(A⁻¹)ᵀ m, A y⟩ = ⟨m, y⟩`. -/
lemma dual_dot_mulVec {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) (m y : ι → ℝ) :
    (A⁻¹ᵀ *ᵥ m) ⬝ᵥ (A *ᵥ y) = m ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose, vecMul_vecMul,
    nonsing_inv_mul A ((isUnit_iff_ne_zero).2 hA), vecMul_one]

omit [DecidableEq ι] in
/-- The Gaussian integral
`∫ e^{-2πi⟨w,z⟩} ρ_s(z - c) dz = (√(2π) s)^n ρ_{1/(2πs)}(w) e^{-2πi⟨w,c⟩}`. -/
lemma integral_gauss_char {s : ℝ} (hs : 0 < s) (c w : ι → ℝ) :
    ∫ z : ι → ℝ, Complex.exp (-(2 * π * Complex.I) * ((w ⬝ᵥ z : ℝ) : ℂ)) *
        ((rhoR s (z - c) : ℝ) : ℂ) =
      (((√(2 * π) * s) ^ Fintype.card ι * rhoR (1 / (2 * π * s)) w : ℝ) : ℂ) *
        Complex.exp (-(2 * π * Complex.I) * ((w ⬝ᵥ c : ℝ) : ℂ)) := by
  have hpi := pi_pos
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  set b : ι → ℂ := fun _ => (1 / (2 * s ^ 2) : ℂ)
  set cc : ι → ℂ := fun i => (c i : ℂ) / (s : ℂ) ^ 2 - 2 * π * Complex.I * (w i : ℂ)
  set E : ℂ := Complex.exp (-∑ i, (c i : ℂ) ^ 2 / (2 * (s : ℂ) ^ 2))
  have hb : ∀ i, 0 < (b i).re := by
    intro i
    simp only [b]
    have : (1 / (2 * (s : ℂ) ^ 2)) = ((1 / (2 * s ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]; positivity
  have hint : ∀ z : ι → ℝ, Complex.exp (-(2 * π * Complex.I) * ((w ⬝ᵥ z : ℝ) : ℂ)) *
      ((rhoR s (z - c) : ℝ) : ℂ) =
      Complex.exp (-∑ i, b i * (z i : ℂ) ^ 2 + ∑ i, cc i * (z i : ℂ)) * E := by
    intro z
    rw [rhoR, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [b, cc, sqNorm, dotProduct, Pi.sub_apply]
    push_cast
    rw [neg_div, sum_div, mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring
  simp_rw [hint]
  rw [integral_mul_const, GaussianFourier.integral_cexp_neg_sum_mul_add hb cc, prod_mul_distrib]
  -- the constant factor
  have hK : ∏ _i : ι, (π / b _i) ^ (1 / 2 : ℂ) = (((√(2 * π) * s) ^ Fintype.card ι : ℝ) : ℂ) := by
    have e : ∀ i, (π / b i) ^ (1 / 2 : ℂ) = ((√(2 * π) * s : ℝ) : ℂ) := by
      intro i
      have e1 : (π : ℂ) / b i = ((2 * π * s ^ 2 : ℝ) : ℂ) := by
        simp only [b]; push_cast; field_simp
      rw [e1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hs.le]
    rw [prod_congr rfl fun i _ => e i, prod_const, card_univ]
    push_cast; ring
  rw [hK, ← Complex.exp_sum, mul_assoc, Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [rhoR_dual, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [b, cc, sqNorm, dotProduct]
  push_cast
  simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Fourier transform of `y ↦ ρ_s(Ay - c)`** at `m ∈ ℤ^ι`, with `D = (A⁻¹)ᵀ`:
`(√(2π) s)^n / |det A| · ρ_{1/(2πs)}(Dm) e^{-2πi⟨Dm, c⟩}`. -/
lemma fourierZd_rhoR {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {s : ℝ} (hs : 0 < s) (c : ι → ℝ)
    (m : ι → ℤ) :
    fourierZd (fun y => ((rhoR s (A *ᵥ y - c) : ℝ) : ℂ)) m =
      (((√(2 * π) * s) ^ Fintype.card ι / |A.det| *
        rhoR (1 / (2 * π * s)) (A⁻¹ᵀ *ᵥ zcast m) : ℝ) : ℂ) *
        Complex.exp (-(2 * π * Complex.I) * (((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c : ℝ) : ℂ)) := by
  set w := A⁻¹ᵀ *ᵥ zcast m
  set H : (ι → ℝ) → ℂ := fun z => Complex.exp (-(2 * π * Complex.I) * ((w ⬝ᵥ z : ℝ) : ℂ)) *
    ((rhoR s (z - c) : ℝ) : ℂ)
  have hH : Continuous H := by
    simp only [H]
    refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp
      ((continuous_rhoR s).comp (continuous_id.sub continuous_const)))
  have e1 : ∀ y, echar m y * ((rhoR s (A *ᵥ y - c) : ℝ) : ℂ) = H (Matrix.toLin' A y) := by
    intro y
    simp only [H, Matrix.toLin'_apply, echar]
    congr 2
    rw [dual_dot_mulVec hA]
    simp [dotProduct, zcast]
  rw [fourierZd]
  simp_rw [e1]
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ι → ℝ)))
    hdet
  have hφ : Continuous (Matrix.toLin' A) := LinearMap.continuous_of_finiteDimensional _
  rw [← integral_map hφ.aemeasurable hH.aestronglyMeasurable, hmap, integral_smul_measure,
    integral_gauss_char hs c w, LinearMap.det_toLin', ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  ring

lemma transpose_mul_inv_transpose {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : Aᵀ * A⁻¹ᵀ = 1 := by
  rw [← transpose_mul, nonsing_inv_mul A ((isUnit_iff_ne_zero).2 hA), transpose_one]

lemma inv_mul_self' {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) : A⁻¹ * A = 1 :=
  nonsing_inv_mul A ((isUnit_iff_ne_zero).2 hA)

/-- **Poisson summation for the Gaussian over `A ℤ^ι`.** For `det A ≠ 0`, `s > 0`, `c ∈ ℝ^ι` and
`D = (A⁻¹)ᵀ`:
`∑_{x ∈ ℤ^ι} ρ_s(Ax - c) = (√(2π) s)^n / |det A| · ∑_{m ∈ ℤ^ι} ρ_{1/(2πs)}(Dm) cos(2π⟨Dm, c⟩)`. -/
theorem poisson_gauss {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    ∑' x : ι → ℤ, rhoR s (A *ᵥ zcast x - c) =
      (√(2 * π) * s) ^ Fintype.card ι / |A.det| *
        ∑' m : ι → ℤ, rhoR (1 / (2 * π * s)) (A⁻¹ᵀ *ᵥ zcast m) *
          cos (2 * π * ((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) := by
  obtain ⟨lam, hlam, hM⟩ := exists_sqn_le_mulVec (inv_mul_self' hA)
  obtain ⟨lam', hlam', hD⟩ := exists_sqn_le_mulVec (transpose_mul_inv_transpose hA)
  set f : (ι → ℝ) → ℂ := fun y => ((rhoR s (A *ᵥ y - c) : ℝ) : ℂ)
  have hf : Continuous f := Complex.continuous_ofReal.comp
    ((continuous_rhoR s).comp ((Continuous.matrix_mulVec continuous_const continuous_id).sub
      continuous_const))
  have hint : Integrable f := (integrable_rhoR_mulVec hlam hM hs c).ofReal
  have hloc : ∀ R : ℝ, ∃ g : (ι → ℤ) → ℝ, Summable g ∧
      ∀ n x, ‖x‖ ≤ R → ‖f (x + zcast n)‖ ≤ g n := by
    intro R
    refine ⟨_, (summable_rho (s := 2 * s / √lam) (by positivity)).mul_left
      (exp ((lam * (Fintype.card ι * R ^ 2) / 2 + sqNorm c) / (2 * s ^ 2))), fun n x hx => ?_⟩
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rhoR_pos _ _)]
    exact rhoR_majorant hlam hM hs c R n x hx
  have hK : 0 < (√(2 * π) * s) ^ Fintype.card ι / |A.det| := by
    have := abs_pos.2 hA; positivity
  have hF : Summable (fourierZd f) := by
    refine Summable.of_norm ?_
    have hS := summable_rhoR_mulVec hlam' hD (t := 1 / (2 * π * s)) (by positivity) 0
    refine (hS.mul_left ((√(2 * π) * s) ^ Fintype.card ι / |A.det|)).congr fun m => ?_
    rw [fourierZd_rhoR hA hs c m, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hK (rhoR_pos _ _)), sub_zero]
    have : -(2 * π * Complex.I) * (((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c : ℝ) : ℂ) =
        ((-(2 * π * ((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := Complex.reCLM.hasSum (poisson_Zd f hf hint hloc hF)
  have hsumR : Summable fun x : ι → ℤ => rhoR s (A *ᵥ zcast x - c) :=
    summable_rhoR_mulVec hlam hM hs c
  simp only [Complex.reCLM_apply, f] at h
  rw [← Complex.ofReal_tsum, Complex.ofReal_re] at h
  rw [← h.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [fourierZd_rhoR hA hs c m, Complex.re_ofReal_mul]
  have : -(2 * π * Complex.I) * (((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c : ℝ) : ℂ) =
      ((-(2 * π * ((A⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re, cos_neg]
  ring

end Fourier

end Falcon
