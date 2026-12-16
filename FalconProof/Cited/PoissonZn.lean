import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Poisson summation over `ℤ^d`

For a continuous integrable `f : ℝ^d → ℂ` whose translates `f(· + n)` have a summable majorant on
every bounded set, and whose Fourier transform `𝓕f(m) = ∫ f(x) e^{-2πi⟨m,x⟩} dx` is summable
over `ℤ^d`,
`∑_{n ∈ ℤ^d} f(n) = ∑_{m ∈ ℤ^d} 𝓕f(m)` (`poisson_Zd`).

Proof: the periodisation `P(x) = ∑_n f(x + n)` is continuous and `ℤ^d`-periodic, so it is a
continuous function on the torus `UnitAddTorus d`. Its Fourier coefficients are
`∫_{(0,1]^d} e^{-2πi⟨m,x⟩} P(x) dx = ∑_n ∫_{(0,1]^d} e^{-2πi⟨m,x+n⟩} f(x+n) dx = 𝓕f(m)`, the last
step because `[0,1)^d` is a fundamental domain of `ℤ^d` (`ZSpan.isAddFundamentalDomain`). Since
the coefficients are summable, the Fourier series converges to `P` everywhere
(`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`); evaluate at `0`.
-/

open MeasureTheory Set Real

noncomputable section

namespace Falcon

variable {d : Type*} [Fintype d]

/-- The point of `ℝ^d` with integer coordinates `n`. -/
def zcast (n : d → ℤ) : d → ℝ := fun i => (n i : ℝ)

omit [Fintype d] in
lemma zcast_add (m n : d → ℤ) : zcast (m + n) = zcast m + zcast n := by
  ext i; simp [zcast]

/-- `e_m(x) = exp(-2πi ⟨m, x⟩)`. -/
def echar (m : d → ℤ) (x : d → ℝ) : ℂ :=
  Complex.exp (-(2 * π * Complex.I) * ∑ i, (m i : ℂ) * (x i : ℂ))

lemma norm_echar (m : d → ℤ) (x : d → ℝ) : ‖echar m x‖ = 1 := by
  have : ∑ i, (m i : ℂ) * (x i : ℂ) = ((∑ i, (m i : ℝ) * x i : ℝ) : ℂ) := by push_cast; rfl
  rw [echar, this, Complex.norm_exp]
  simp

lemma continuous_echar (m : d → ℤ) : Continuous (echar m) := by
  unfold echar; fun_prop

lemma echar_add_zcast (m n : d → ℤ) (x : d → ℝ) : echar m (x + zcast n) = echar m x := by
  rw [echar, echar]
  have : ∑ i, (m i : ℂ) * ((x + zcast n) i : ℂ) =
      ∑ i, (m i : ℂ) * (x i : ℂ) + ((∑ i, m i * n i : ℤ) : ℂ) := by
    push_cast [zcast, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [this, mul_add, Complex.exp_add]
  have h1 : Complex.exp (-(2 * π * Complex.I) * ((∑ i, m i * n i : ℤ) : ℂ)) = 1 := by
    rw [show -(2 * π * Complex.I) * ((∑ i, m i * n i : ℤ) : ℂ) =
      ((-(∑ i, m i * n i) : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

/-- The Fourier transform `𝓕f(m) = ∫ e^{-2πi⟨m,x⟩} f(x) dx` at `m ∈ ℤ^d`. -/
def fourierZd (f : (d → ℝ) → ℂ) (m : d → ℤ) : ℂ := ∫ x, echar m x * f x

/-- The projection `ℝ^d → (ℝ/ℤ)^d`. -/
def torusProj (x : d → ℝ) : UnitAddTorus d := fun i => ((x i : ℝ) : UnitAddCircle)

omit [Fintype d] in
lemma isOpenQuotientMap_torusProj : IsOpenQuotientMap (torusProj (d := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

omit [Fintype d] in
lemma torusProj_eq_iff {x y : d → ℝ} (h : torusProj x = torusProj y) :
    ∃ k : d → ℤ, x = y + zcast k := by
  have : ∀ i, ∃ k : ℤ, x i = y i + k := by
    intro i
    have hi := congrFun h i
    simp only [torusProj] at hi
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hi)
    exact ⟨k, by simp at hk; linarith⟩
  choose k hk using this
  exact ⟨k, funext fun i => by simp [zcast, hk i]⟩

/-- `[0,1)^d` is a fundamental domain of `ℤ^d`, written over `d → ℤ`: for integrable `h`,
`∫ h = ∑_{n ∈ ℤ^d} ∫_{(0,1]^d} h(x + n) dx`. -/
lemma integral_eq_tsum_box {h : (d → ℝ) → ℂ} (hh : Integrable h) :
    ∫ x, h x = ∑' n : d → ℤ, ∫ x in {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1}, h (x + zcast n) := by
  set G := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ d))).toAddSubgroup
  have hFD := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ d) (volume : Measure (d → ℝ))
  have hmem : ∀ n : d → ℤ, zcast n ∈ G := by
    intro n
    rw [Submodule.mem_toAddSubgroup, Module.Basis.mem_span_iff_repr_mem]
    intro i
    exact ⟨n i, by simp [zcast]⟩
  have hfl : ∀ g : G, zcast (fun i => ⌊(g : d → ℝ) i⌋) = g := by
    intro g
    have := (Module.Basis.mem_span_iff_repr_mem ℤ (Pi.basisFun ℝ d) (g : d → ℝ)).1
      (Submodule.mem_toAddSubgroup _ |>.1 g.2)
    funext i
    obtain ⟨k, hk⟩ := this i
    simp only [Pi.basisFun_repr] at hk
    simp [zcast, ← hk]
  let e : (d → ℤ) ≃ G :=
    { toFun := fun n => ⟨zcast n, hmem n⟩
      invFun := fun g i => ⌊(g : d → ℝ) i⌋
      left_inv := fun n => by funext i; simp [zcast]
      right_inv := fun g => Subtype.ext (hfl g) }
  have : Countable G := e.symm.injective.countable
  rw [hFD.integral_eq_tsum'' h hh, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  have hae : (ZSpan.fundamentalDomain (Pi.basisFun ℝ d) : Set (d → ℝ)) =ᵐ[volume]
      {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
    rw [ZSpan.fundamentalDomain_pi_basisFun]
    have h1 := (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : d => (volume : Measure ℝ))
      (f := fun _ => (0 : ℝ)) (g := fun _ => 1))
    have h2 := (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : d => (volume : Measure ℝ))
      (f := fun _ => (0 : ℝ)) (g := fun _ => 1))
    have e2 : {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1} = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by
      ext; simp
    rw [e2, ← volume_pi] at *
    exact h1.trans h2.symm
  rw [setIntegral_congr_set hae]
  refine setIntegral_congr_fun (by
    have : {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1} = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by ext; simp
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x _ => ?_
  change h (zcast n + x) = h (x + zcast n)
  rw [add_comm]

/-- **Poisson summation over `ℤ^d`.** -/
theorem poisson_Zd (f : (d → ℝ) → ℂ) (hf : Continuous f) (hint : Integrable f)
    (hloc : ∀ R : ℝ, ∃ g : (d → ℤ) → ℝ, Summable g ∧
      ∀ n x, ‖x‖ ≤ R → ‖f (x + zcast n)‖ ≤ g n)
    (hF : Summable (fourierZd f)) :
    HasSum (fourierZd f) (∑' n : d → ℤ, f (zcast n)) := by
  classical
  set P : (d → ℝ) → ℂ := fun x => ∑' n : d → ℤ, f (x + zcast n) with hP
  -- continuity of the periodisation
  have hPc : Continuous P := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨g, hg, hb⟩ := hloc (‖x₀‖ + 1)
    have hon : ContinuousOn P (Metric.ball x₀ 1) :=
      continuousOn_tsum (fun n => (hf.comp (continuous_id.add continuous_const)).continuousOn) hg
        fun n x hx => hb n x (by
          have := norm_le_norm_add_norm_sub' x x₀
          rw [Metric.mem_ball, dist_eq_norm] at hx
          linarith)
    exact hon.continuousAt (Metric.ball_mem_nhds x₀ one_pos)
  -- periodicity
  have hPper : ∀ x (k : d → ℤ), P (x + zcast k) = P x := by
    intro x k
    simp only [hP]
    have := (Equiv.addLeft k).tsum_eq (fun n => f (x + zcast n))
    rw [← this]
    refine tsum_congr fun n => ?_
    simp [zcast_add, add_assoc]
  -- the function on the torus
  have hq := isOpenQuotientMap_torusProj (d := d)
  set F : UnitAddTorus d → ℂ := fun θ => P (Function.surjInv hq.surjective θ)
  have hFP : ∀ x, F (torusProj x) = P x := by
    intro x
    obtain ⟨k, hk⟩ := torusProj_eq_iff (Function.surjInv_eq hq.surjective (torusProj x))
    simp only [F]
    rw [hk, hPper]
  have hFc : Continuous F := by
    rw [hq.isQuotientMap.continuous_iff]
    exact hPc.congr fun x => (hFP x).symm
  let Fc : C(UnitAddTorus d, ℂ) := ⟨F, hFc⟩
  -- the Fourier coefficients
  set S : Set (d → ℝ) := {x : d → ℝ | ∀ i, x i ∈ Ioc 0 1}
  have hSm : MeasurableSet S := by
    have : S = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by ext; simp [S]
    rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hSvol : volume S < ⊤ := by
    have : S = Set.pi univ fun _ => Ioc (0 : ℝ) 1 := by ext; simp [S]
    rw [this, volume_pi_pi]
    simp
  have hSnorm : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    intro x hx
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have := hx i
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hcoef : ∀ m, UnitAddTorus.mFourierCoeff Fc m = fourierZd f m := by
    intro m
    obtain ⟨g, hg, hb⟩ := hloc 1
    rw [UnitAddTorus.mFourierCoeff_eq_integral Fc m 0]
    simp only [Pi.zero_apply, zero_add]
    have hchar : ∀ x : d → ℝ, UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle)) =
        echar m x := by
      intro x
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_coe_apply,
        echar]
      rw [← Complex.exp_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have hFx : ∀ x : d → ℝ, Fc (fun i => (x i : UnitAddCircle)) = P x := fun x => hFP x
    simp_rw [hchar, hFx, smul_eq_mul]
    -- swap the sum and the integral over the box
    have hint_n : ∀ n : d → ℤ, Integrable (fun x => echar m x * f (x + zcast n))
        (volume.restrict S) := by
      intro n
      have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSvol.ne
      refine Integrable.mono' (integrable_const (g n)) ?_ ?_
      · exact ((continuous_echar m).mul (hf.comp (continuous_id.add continuous_const)))
          |>.aestronglyMeasurable
      · refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun x hx => ?_)
        rw [norm_mul, norm_echar, one_mul]
        exact hb n x (hSnorm x hx)
    have hsum_n : Summable fun n : d → ℤ =>
        ∫ x in S, ‖echar m x * f (x + zcast n)‖ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
        (fun n => ?_) (hg.mul_right (volume.real S))
      calc ∫ x in S, ‖echar m x * f (x + zcast n)‖
          ≤ ∫ _ in S, g n := by
            have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSvol.ne
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) ?_
            refine (ae_restrict_iff' hSm).2 (Filter.Eventually.of_forall fun x hx => ?_)
            dsimp only
            rw [norm_mul, norm_echar, one_mul]
            exact hb n x (hSnorm x hx)
        _ = g n * volume.real S := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hswap := integral_tsum_of_summable_integral_norm hint_n hsum_n
    have e1 : ∫ x in S, echar m x * P x = ∫ x in S, ∑' n : d → ℤ, echar m x * f (x + zcast n) := by
      refine setIntegral_congr_fun hSm fun x _ => ?_
      simp only [hP]
      rw [tsum_mul_left]
    rw [e1, ← hswap]
    -- unfold the integral over `ℝ^d`
    have hh : Integrable fun x => echar m x * f x := by
      refine Integrable.mono' hint.norm ((continuous_echar m).mul hf).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_echar, one_mul]
    rw [fourierZd, integral_eq_tsum_box hh]
    refine tsum_congr fun n => setIntegral_congr_fun hSm fun x _ => ?_
    rw [echar_add_zcast]
  have hsumC : Summable (UnitAddTorus.mFourierCoeff Fc) := by
    rw [show UnitAddTorus.mFourierCoeff Fc = fourierZd f from funext hcoef]; exact hF
  have hser := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsumC 0
  have h0 : ∀ m : d → ℤ, UnitAddTorus.mFourier m (0 : UnitAddTorus d) = 1 := by
    intro m
    simp [UnitAddTorus.mFourier]
  simp only [h0, smul_eq_mul, mul_one, hcoef] at hser
  have hF0 : Fc 0 = ∑' n : d → ℤ, f (zcast n) := by
    have : (0 : UnitAddTorus d) = torusProj 0 := by
      funext i; simp [torusProj]
    change F 0 = _
    rw [this, hFP]
    simp [hP]
  rw [hF0] at hser
  exact hser

end Falcon
