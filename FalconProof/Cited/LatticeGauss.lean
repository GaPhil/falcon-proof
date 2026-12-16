import FalconProof.Cited.PoissonGauss
import FalconProof.Cited.Smoothing
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Gaussians over a full-rank lattice: the smoothing parameter, Lemma 5 and Lemma 2

Let `Λ ⊆ ℝ^ι` be a full-rank lattice (`IsZLattice ℝ Λ`, discrete), with the basis
`IsZLattice.basis Λ` written as the columns of the matrix `latMat Λ`, so
`Λ = latMat Λ · ℤ^ι` and `det(Λ) = covolume Λ = |det (latMat Λ)|`.

* `dualLat Λ = Λ* = {w : ⟨w, v⟩ ∈ ℤ for all v ∈ Λ}`; `dualEquiv` identifies it with
  `(latMat Λ)⁻ᵀ ℤ^ι`.
* `dualMassL Λ s = ρ_{1/(2πs)}(Λ* ∖ {0})` and `smoothingL Λ ε = η_ε(Λ)`, the infimum of all `s > 0`
  with `ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε`, as in the paper (preliminaries, before Lemma 4).
  `smoothingL_le_iff`: for `ε, s > 0`, `η_ε(Λ) ≤ s ↔ ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε`.
* `lemma5`: **Lemma 5** (implicit in [MR07, Lem. 4.4]). For `0 < ε < 1`, `s ≥ η_ε(Λ)` and every
  centre `c`, `ρ_{s,c}(Λ) ∈ [1-ε, 1+ε] · (√(2π) s)^n / det(Λ)`.
* `lemma2`: **Lemma 2** (unnormalised version of [ADRS15, Lem. 2]). For `s > 0`, `τ ≥ 1` and
  every shift `t`, `Pr_{z ← D_{Λ+t,s}}[‖z‖₂ > τ s √n] ≤ ρ_s(Λ)/ρ_s(Λ + t) · (√(e^{1-τ²} τ²))^n`.
  Its proof bounds the mass `ρ_s({z ∈ Λ + t : ‖z‖₂ > τ s √n}) ≤ ρ_s(Λ) · (√(e^{1-τ²} τ²))^n`
  (`tail_mass_le`) and divides by `ρ_s(Λ + t)`.

Both lemmas follow from Poisson summation (`poisson_gauss`):
`ρ_{s,c}(Λ) = (√(2π) s)^n / det(Λ) · ∑_{w ∈ Λ*} ρ_{1/(2πs)}(w) cos(2π⟨w, c⟩)`.
For Lemma 2 the proof is Banaszczyk's: `ρ_{τs}(Λ + t) ≤ ρ_{τs}(Λ) ≤ τ^n ρ_s(Λ)`, and
`ρ_s(z) ≤ e^{-n(τ²-1)/2} ρ_{τs}(z)` when `‖z‖₂ > τ s √n`.
-/

open MeasureTheory Real Finset Matrix ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]

/-! ### The dual mass of a matrix lattice `D ℤ^ι` -/

section DualMass

/-- `∑_{m ∈ ℤ^ι, m ≠ 0} ρ_{1/(2πs)}(Dm)`. -/
def dualMassMat (D : Matrix ι ι ℝ) (s : ℝ) : ℝ :=
  ∑' m : ι → ℤ, if m = 0 then 0 else rhoR (1 / (2 * π * s)) (D *ᵥ zcast m)

variable {D : Matrix ι ι ℝ} {lam : ℝ} (hlam : 0 < lam) (hD : ∀ u, lam * sqNorm u ≤ sqNorm (D *ᵥ u))
include hlam hD

lemma summable_dualMassMat {s : ℝ} (hs : 0 < s) :
    Summable fun m : ι → ℤ => if m = 0 then 0 else rhoR (1 / (2 * π * s)) (D *ᵥ zcast m) := by
  have h := summable_rhoR_mulVec hlam hD (t := 1 / (2 * π * s)) (by positivity) 0
  simp only [sub_zero] at h
  exact h.of_nonneg_of_le (fun m => by split_ifs <;> simp [(rhoR_pos _ _).le])
    (fun m => by split_ifs <;> simp [(rhoR_pos _ _).le])

omit hlam hD in
lemma dualMassMat_nonneg (s : ℝ) : 0 ≤ dualMassMat D s :=
  tsum_nonneg fun m => by split_ifs <;> simp [(rhoR_pos _ _).le]

lemma dualMassMat_anti {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') :
    dualMassMat D s' ≤ dualMassMat D s := by
  refine (summable_dualMassMat hlam hD (hs.trans_le hss')).tsum_le_tsum (fun m => ?_)
    (summable_dualMassMat hlam hD hs)
  split_ifs
  · rfl
  · rw [rhoR_dual, rhoR_dual]
    refine exp_le_exp.2 ?_
    have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le hss' 2
    have hk := sqn_nonneg (D *ᵥ zcast m)
    have hp : 0 ≤ 2 * π ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp) hk
    linarith

/-- `∑_{m ≠ 0} ρ_{1/(2πs)}(Dm) ≤ ρ_{1/(2π s√λ)}(ℤ^ι ∖ {0})`. -/
lemma dualMassMat_le {s : ℝ} (hs : 0 < s) : dualMassMat D s ≤ dualMass ι (s * √lam) := by
  have hs' : 0 < s * √lam := by positivity
  refine (summable_dualMassMat hlam hD hs).tsum_le_tsum (fun m => ?_) (summable_dualMass hs')
  split_ifs
  · rfl
  · rw [rhoR_dual, rho_dual]
    refine exp_le_exp.2 ?_
    have h := hD (zcast m)
    rw [mul_pow, sq_sqrt hlam.le, ← sqn_zcast]
    have hp : 0 ≤ 2 * π ^ 2 * s ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h hp]

lemma dualMassMat_set_nonempty {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ | 0 < s ∧ dualMassMat D s ≤ ε}.Nonempty := by
  obtain ⟨s₁, hs₁, hd⟩ := smoothingSet_nonempty (ι := ι) hε
  have hl := Real.sqrt_pos.2 hlam
  refine ⟨s₁ / √lam, div_pos hs₁ hl, (dualMassMat_le hlam hD (div_pos hs₁ hl)).trans ?_⟩
  rwa [div_mul_cancel₀ _ hl.ne']

/-- For `ε, s > 0`: `inf {s' > 0 : dualMassMat D s' ≤ ε} ≤ s ↔ dualMassMat D s ≤ ε`. -/
lemma sInf_dualMassMat_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    sInf {s : ℝ | 0 < s ∧ dualMassMat D s ≤ ε} ≤ s ↔ dualMassMat D s ≤ ε := by
  set S := {s : ℝ | 0 < s ∧ dualMassMat D s ≤ ε}
  have hne : S.Nonempty := dualMassMat_set_nonempty hlam hD hε
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  constructor
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · obtain ⟨s', ⟨hs', hd⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
      exact (dualMassMat_anti hlam hD hs' hlt'.le).trans hd
    · have hmem : s ∈ closure S := heq ▸ csInf_mem_closure hne hbdd
      refine (summable_dualMassMat hlam hD hs).tsum_le_of_sum_le fun F => ?_
      set g : (ι → ℤ) → ℝ → ℝ := fun m t => if m = 0 then 0 else
        exp (-(2 * π ^ 2 * t ^ 2) * sqNorm (D *ᵥ zcast m))
      have hg : ∀ m t, (if m = 0 then 0 else rhoR (1 / (2 * π * t)) (D *ᵥ zcast m)) = g m t := by
        intro m t; simp only [g]; split_ifs
        · rfl
        · rw [rhoR_dual]
      have hcl : IsClosed {t : ℝ | ∑ m ∈ F, g m t ≤ ε} :=
        isClosed_le (continuous_finsetSum _ fun m _ => by
          simp only [g]; split_ifs <;> fun_prop) continuous_const
      have hsub : S ⊆ {t : ℝ | ∑ m ∈ F, g m t ≤ ε} := by
        intro t ⟨ht, hd⟩
        refine le_trans (le_of_eq ?_) (((summable_dualMassMat hlam hD ht).sum_le_tsum F
          fun m _ => by split_ifs <;> simp [(rhoR_pos _ _).le]).trans hd)
        exact sum_congr rfl fun m _ => (hg m t).symm
      have := hcl.closure_subset_iff.2 hsub hmem
      exact le_trans (le_of_eq (sum_congr rfl fun m _ => hg m s)) this
  · intro h
    exact csInf_le hbdd ⟨hs, h⟩

end DualMass

/-! ### A full-rank lattice and its dual -/

variable (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The matrix whose columns are the basis vectors `IsZLattice.basis Λ`. -/
def latMat : Matrix ι ι ℝ := (Matrix.of ((↑) ∘ IsZLattice.basis Λ))ᵀ

lemma latMat_mulVec (x : ι → ℤ) :
    latMat Λ *ᵥ zcast x = (((IsZLattice.basis Λ).equivFun.symm x : Λ) : ι → ℝ) := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  funext k
  simp only [latMat, mulVec, dotProduct, transpose_apply, of_apply, Function.comp_apply,
    zcast, Finset.sum_apply, Submodule.coe_smul, zsmul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma covolume_eq_latMat [DecidableEq ι] : covolume Λ = |(latMat Λ).det| := by
  rw [covolume_eq_det Λ (IsZLattice.basis Λ), latMat, det_transpose]

lemma latMat_det_ne [DecidableEq ι] : (latMat Λ).det ≠ 0 := by
  have := covolume_pos Λ
  rw [covolume_eq_latMat] at this
  exact abs_pos.1 this

/-- `∑_{v ∈ Λ} φ(v) = ∑_{x ∈ ℤ^ι} φ(Bx)` for `B = latMat Λ`. -/
lemma tsum_lattice (φ : (ι → ℝ) → ℝ) :
    ∑' v : Λ, φ v = ∑' x : ι → ℤ, φ (latMat Λ *ᵥ zcast x) := by
  rw [← ((IsZLattice.basis Λ).equivFun.symm.toEquiv.tsum_eq (fun v : Λ => φ v))]
  exact tsum_congr fun x => by rw [latMat_mulVec]; rfl

lemma summable_lattice_iff (φ : (ι → ℝ) → ℝ) :
    Summable (fun v : Λ => φ v) ↔ Summable fun x : ι → ℤ => φ (latMat Λ *ᵥ zcast x) := by
  rw [← ((IsZLattice.basis Λ).equivFun.symm.toEquiv.summable_iff (f := fun v : Λ => φ v))]
  exact summable_congr fun x => by rw [latMat_mulVec]; rfl

lemma mem_lattice_iff (v : ι → ℝ) : v ∈ Λ ↔ ∃ x : ι → ℤ, latMat Λ *ᵥ zcast x = v := by
  constructor
  · intro hv
    refine ⟨(IsZLattice.basis Λ).equivFun ⟨v, hv⟩, ?_⟩
    rw [latMat_mulVec, LinearEquiv.symm_apply_apply]
  · rintro ⟨x, rfl⟩
    rw [latMat_mulVec]; exact Submodule.coe_mem _

/-- The dual lattice `Λ* = {w : ⟨w, v⟩ ∈ ℤ for all v ∈ Λ}`. -/
def dualLat : Set (ι → ℝ) := {w | ∀ v ∈ Λ, ∃ k : ℤ, w ⬝ᵥ v = k}

lemma latMat_transpose_mulVec_int (w : ι → ℝ) (hw : w ∈ dualLat Λ) (j : ι) :
    ∃ k : ℤ, ((latMat Λ)ᵀ *ᵥ w) j = k := by
  obtain ⟨k, hk⟩ := hw _ (IsZLattice.basis Λ j).2
  refine ⟨k, ?_⟩
  rw [← hk]
  simp only [latMat, transpose_transpose, mulVec, dotProduct, of_apply, Function.comp_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- `Λ* = (latMat Λ)⁻ᵀ ℤ^ι`. -/
def dualEquiv [DecidableEq ι] : (ι → ℤ) ≃ dualLat Λ where
  toFun m := ⟨(latMat Λ)⁻¹ᵀ *ᵥ zcast m, fun v hv => by
    obtain ⟨x, rfl⟩ := (mem_lattice_iff Λ v).1 hv
    refine ⟨∑ i, m i * x i, ?_⟩
    rw [dual_dot_mulVec (latMat_det_ne Λ)]
    simp [dotProduct, zcast]⟩
  invFun w j := ⌊((latMat Λ)ᵀ *ᵥ (w : ι → ℝ)) j⌋
  left_inv m := by
    funext j
    simp only
    rw [mulVec_mulVec, transpose_mul_inv_transpose (latMat_det_ne Λ), one_mulVec]
    simp [zcast]
  right_inv w := by
    apply Subtype.ext
    have h : zcast (fun j => ⌊((latMat Λ)ᵀ *ᵥ (w : ι → ℝ)) j⌋) = (latMat Λ)ᵀ *ᵥ (w : ι → ℝ) := by
      funext j
      obtain ⟨k, hk⟩ := latMat_transpose_mulVec_int Λ w w.2 j
      simp [zcast, hk]
    simp only
    rw [h, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _
      ((isUnit_iff_ne_zero).2 (latMat_det_ne Λ)), transpose_one, one_mulVec]

lemma dualEquiv_eq_zero_iff [DecidableEq ι] (m : ι → ℤ) :
    ((dualEquiv Λ m : dualLat Λ) : ι → ℝ) = 0 ↔ m = 0 := by
  constructor
  · intro h
    have := (dualEquiv Λ).left_inv m
    rw [← this]
    change (fun j => ⌊((latMat Λ)ᵀ *ᵥ ((dualEquiv Λ m : dualLat Λ) : ι → ℝ)) j⌋) = 0
    rw [h]; funext j; simp
  · rintro rfl
    change (latMat Λ)⁻¹ᵀ *ᵥ zcast 0 = 0
    have : zcast (0 : ι → ℤ) = 0 := by funext; simp [zcast]
    rw [this, mulVec_zero]

/-- `ρ_{1/(2πs)}(Λ* ∖ {0})`. -/
def dualMassL (s : ℝ) : ℝ :=
  ∑' w : dualLat Λ, if (w : ι → ℝ) = 0 then 0 else rhoR (1 / (2 * π * s)) (w : ι → ℝ)

/-- The smoothing parameter `η_ε(Λ)` in the paper's units: the infimum of all `s > 0` with
`ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε`. By `smoothingL_le_iff` the infimum is attained for `ε > 0`. -/
def smoothingL (ε : ℝ) : ℝ := sInf {s : ℝ | 0 < s ∧ dualMassL Λ s ≤ ε}

lemma dualMassL_eq [DecidableEq ι] (s : ℝ) : dualMassL Λ s = dualMassMat (latMat Λ)⁻¹ᵀ s := by
  rw [dualMassL, dualMassMat, ← (dualEquiv Λ).tsum_eq]
  refine tsum_congr fun m => ?_
  by_cases hm : m = 0
  · subst hm
    simp [(dualEquiv_eq_zero_iff Λ 0).2 rfl]
  · simp only [(dualEquiv_eq_zero_iff Λ m), hm, ite_false]
    rfl

lemma exists_lam_dual [DecidableEq ι] :
    ∃ lam : ℝ, 0 < lam ∧ ∀ u, lam * sqNorm u ≤ sqNorm ((latMat Λ)⁻¹ᵀ *ᵥ u) :=
  exists_sqn_le_mulVec (transpose_mul_inv_transpose (latMat_det_ne Λ))

/-- For `ε, s > 0`: `η_ε(Λ) ≤ s ↔ ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε`. -/
theorem smoothingL_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    smoothingL Λ ε ≤ s ↔ dualMassL Λ s ≤ ε := by
  classical
  obtain ⟨lam, hlam, hD⟩ := exists_lam_dual Λ
  have e : {s : ℝ | 0 < s ∧ dualMassL Λ s ≤ ε} =
      {s : ℝ | 0 < s ∧ dualMassMat (latMat Λ)⁻¹ᵀ s ≤ ε} := by
    ext t; simp [dualMassL_eq]
  rw [smoothingL, e, dualMassL_eq]
  exact sInf_dualMassMat_le_iff hlam hD hε hs

/-! ### Poisson summation over `Λ` -/

/-- `ρ_{s,c}(Λ) = (√(2π) s)^n / det(Λ) · ∑_{m ∈ ℤ^ι} ρ_{1/(2πs)}(Dm) cos(2π⟨Dm, c⟩)` with
`D = (latMat Λ)⁻ᵀ`, so that `D ℤ^ι = Λ*`. -/
theorem poisson_lattice [DecidableEq ι] {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    ∑' v : Λ, rhoR s ((v : ι → ℝ) - c) =
      (√(2 * π) * s) ^ Fintype.card ι / covolume Λ *
        ∑' m : ι → ℤ, rhoR (1 / (2 * π * s)) ((latMat Λ)⁻¹ᵀ *ᵥ zcast m) *
          cos (2 * π * (((latMat Λ)⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) := by
  rw [tsum_lattice Λ (fun v => rhoR s (v - c)), covolume_eq_latMat]
  exact poisson_gauss (latMat_det_ne Λ) hs c

lemma summable_lattice {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    Summable fun v : Λ => rhoR s ((v : ι → ℝ) - c) := by
  classical
  obtain ⟨lam, hlam, hM⟩ := exists_sqn_le_mulVec (inv_mul_self' (latMat_det_ne Λ))
  rw [summable_lattice_iff Λ (fun v => rhoR s (v - c))]
  exact summable_rhoR_mulVec hlam hM hs c

/-- The Fourier side `T(c) = ∑_m ρ_{1/(2πs)}(Dm) cos(2π⟨Dm, c⟩)` lies in `[1 - δ, 1 + δ]`, where
`δ = ρ_{1/(2πs)}(Λ* ∖ {0})`. -/
lemma fourier_lattice_bounds [DecidableEq ι] {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    1 - dualMassL Λ s ≤ ∑' m : ι → ℤ, rhoR (1 / (2 * π * s)) ((latMat Λ)⁻¹ᵀ *ᵥ zcast m) *
        cos (2 * π * (((latMat Λ)⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) ∧
      ∑' m : ι → ℤ, rhoR (1 / (2 * π * s)) ((latMat Λ)⁻¹ᵀ *ᵥ zcast m) *
        cos (2 * π * (((latMat Λ)⁻¹ᵀ *ᵥ zcast m) ⬝ᵥ c)) ≤ 1 + dualMassL Λ s := by
  obtain ⟨lam, hlam, hD⟩ := exists_lam_dual Λ
  set D := (latMat Λ)⁻¹ᵀ
  set a : (ι → ℤ) → ℝ := fun m => rhoR (1 / (2 * π * s)) (D *ᵥ zcast m)
  set f : (ι → ℤ) → ℝ := fun m => a m * cos (2 * π * ((D *ᵥ zcast m) ⬝ᵥ c))
  have hS := summable_dualMassMat hlam hD hs
  have hfS : Summable f := by
    have h := summable_rhoR_mulVec hlam hD (t := 1 / (2 * π * s)) (by positivity) 0
    simp only [sub_zero] at h
    refine Summable.of_norm_bounded h fun m => ?_
    simp only [f, a, Real.norm_eq_abs, abs_mul, abs_of_pos (rhoR_pos _ _)]
    exact mul_le_of_le_one_right (rhoR_pos _ _).le (abs_cos_le_one _)
  have hsplit := hfS.tsum_eq_add_tsum_ite 0
  have hz : zcast (0 : ι → ℤ) = 0 := by funext; simp [zcast]
  have hf0 : f 0 = 1 := by simp [f, a, hz, rhoR_zero_vec]
  rw [hf0] at hsplit
  have hite : Summable fun m : ι → ℤ => if m = 0 then 0 else f m := by
    refine Summable.of_norm_bounded hS fun m => ?_
    split_ifs
    · simp
    · simp only [f, a, Real.norm_eq_abs, abs_mul, abs_of_pos (rhoR_pos _ _)]
      exact mul_le_of_le_one_right (rhoR_pos _ _).le (abs_cos_le_one _)
  rw [dualMassL_eq]
  change 1 - dualMassMat D s ≤ ∑' m, f m ∧ ∑' m, f m ≤ 1 + dualMassMat D s
  rw [hsplit]
  constructor
  · have : -dualMassMat D s ≤ ∑' m : ι → ℤ, if m = 0 then 0 else f m := by
      rw [dualMassMat, ← tsum_neg]
      refine hS.neg.tsum_le_tsum (fun m => ?_) hite
      split_ifs
      · simp
      · simp only [f, a]
        have := neg_one_le_cos (2 * π * ((D *ᵥ zcast m) ⬝ᵥ c))
        have := rhoR_pos (1 / (2 * π * s)) (D *ᵥ zcast m)
        nlinarith
    linarith
  · have : (∑' m : ι → ℤ, if m = 0 then 0 else f m) ≤ dualMassMat D s := by
      refine hite.tsum_le_tsum (fun m => ?_) hS
      split_ifs
      · rfl
      · exact mul_le_of_le_one_right (rhoR_pos _ _).le (cos_le_one _)
    linarith

/-! ### Lemma 5 -/

/-- **Lemma 5 (implicit in [MR07, Lem. 4.4]).** For every full-rank lattice `Λ ⊆ ℝ^ι`, centre
`c ∈ ℝ^ι`, `0 < ε < 1` and `s ≥ η_ε(Λ)`,
`ρ_{s,c}(Λ) ∈ [1-ε, 1+ε] · (√(2π) s)^n / det(Λ)`. -/
theorem lemma5 {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (_hε1 : ε < 1) (hη : smoothingL Λ ε ≤ s)
    (c : ι → ℝ) :
    (1 - ε) * ((√(2 * π) * s) ^ Fintype.card ι / covolume Λ) ≤
        ∑' v : Λ, rhoR s ((v : ι → ℝ) - c) ∧
      ∑' v : Λ, rhoR s ((v : ι → ℝ) - c) ≤
        (1 + ε) * ((√(2 * π) * s) ^ Fintype.card ι / covolume Λ) := by
  classical
  have hd := (smoothingL_le_iff Λ hε hs).1 hη
  have hK : 0 < (√(2 * π) * s) ^ Fintype.card ι / covolume Λ := by
    have := covolume_pos Λ; positivity
  obtain ⟨h1, h2⟩ := fourier_lattice_bounds Λ hs c
  rw [poisson_lattice Λ hs c]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le
  · rw [mul_comm (1 + ε)]
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le

/-! ### Lemma 2 -/

/-- `ρ_{τs}(Λ - c) ≤ τ^n ρ_s(Λ)` for `τ ≥ 1` (every centre `c`). -/
lemma rho_scaled_le {s τ : ℝ} (hs : 0 < s) (hτ : 1 ≤ τ) (c : ι → ℝ) :
    ∑' v : Λ, rhoR (τ * s) ((v : ι → ℝ) - c) ≤
      τ ^ Fintype.card ι * ∑' v : Λ, rhoR s ((v : ι → ℝ) - 0) := by
  classical
  obtain ⟨lam, hlam, hD⟩ := exists_lam_dual Λ
  have hτs : 0 < τ * s := by positivity
  set D := (latMat Λ)⁻¹ᵀ
  have hS : ∀ t : ℝ, 0 < t → Summable fun m : ι → ℤ => rhoR (1 / (2 * π * t)) (D *ᵥ zcast m) :=
    fun t ht => by
      have h := summable_rhoR_mulVec hlam hD (t := 1 / (2 * π * t)) (by positivity) 0
      simpa only [sub_zero] using h
  rw [poisson_lattice Λ hτs c, poisson_lattice Λ hs 0]
  have hK : 0 < (√(2 * π) * s) ^ Fintype.card ι / covolume Λ := by
    have := covolume_pos Λ; positivity
  have e : (√(2 * π) * (τ * s)) ^ Fintype.card ι / covolume Λ =
      τ ^ Fintype.card ι * ((√(2 * π) * s) ^ Fintype.card ι / covolume Λ) := by
    rw [show √(2 * π) * (τ * s) = τ * (√(2 * π) * s) by ring, mul_pow, mul_div_assoc]
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK.le) (by positivity)
  simp only [dotProduct_zero, mul_zero, cos_zero, mul_one]
  have hcos : Summable fun m : ι → ℤ => rhoR (1 / (2 * π * (τ * s))) (D *ᵥ zcast m) *
      cos (2 * π * ((D *ᵥ zcast m) ⬝ᵥ c)) := by
    refine Summable.of_norm_bounded (hS _ hτs) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rhoR_pos _ _)]
    exact mul_le_of_le_one_right (rhoR_pos _ _).le (abs_cos_le_one _)
  refine hcos.tsum_le_tsum (fun m => ?_) (hS _ hs)
  refine (mul_le_of_le_one_right (rhoR_pos _ _).le (cos_le_one _)).trans ?_
  rw [rhoR_dual, rhoR_dual]
  refine exp_le_exp.2 ?_
  have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
  have h2 : s ^ 2 ≤ (τ * s) ^ 2 := by
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_right hτ2 (sq_nonneg s)]
  have hk := sqn_nonneg (D *ᵥ zcast m)
  have hp : 0 ≤ 2 * π ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp) hk
  linarith

/-- `√(e^{1-τ²} τ²) = e^{(1-τ²)/2} τ` for `τ ≥ 0`. -/
lemma sqrt_tail_base {τ : ℝ} (hτ : 0 ≤ τ) :
    √(exp (1 - τ ^ 2) * τ ^ 2) = exp ((1 - τ ^ 2) / 2) * τ := by
  rw [Real.sqrt_mul (exp_pos _).le, Real.sqrt_sq hτ]
  congr 1
  rw [show exp (1 - τ ^ 2) = exp ((1 - τ ^ 2) / 2) ^ 2 by rw [← exp_nat_mul]; ring_nf,
    Real.sqrt_sq (exp_pos _).le]

/-- **Proof of Lemma 2, the mass of the tail.** For every full-rank lattice `Λ ⊆ ℝ^ι`, `s > 0`,
shift `t ∈ ℝ^ι` and `τ ≥ 1`, `ρ_s({z ∈ Λ + t : ‖z‖₂ > τ s √n}) ≤ ρ_s(Λ) · (√(e^{1-τ²} τ²))^n`. -/
theorem tail_mass_le {s τ : ℝ} (hs : 0 < s) (hτ : 1 ≤ τ) (t : ι → ℝ) :
    ∑' v : Λ, (if τ * s * √(Fintype.card ι) < √(sqNorm ((v : ι → ℝ) + t)) then
        rhoR s ((v : ι → ℝ) + t) else 0) ≤
      (∑' v : Λ, rhoR s (v : ι → ℝ)) * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ Fintype.card ι := by
  classical
  set n := Fintype.card ι
  have hτs : 0 < τ * s := by positivity
  set q := exp (-(n * (τ ^ 2 - 1)) / 2)
  -- pointwise: on the tail, `ρ_s(z) ≤ e^{-n(τ²-1)/2} ρ_{τs}(z)`
  have hpt : ∀ v : Λ, (if τ * s * √n < √(sqNorm ((v : ι → ℝ) + t)) then
      rhoR s ((v : ι → ℝ) + t) else 0) ≤ q * rhoR (τ * s) ((v : ι → ℝ) - (-t)) := by
    intro v
    rw [sub_neg_eq_add]
    split_ifs with h
    · set S := sqNorm ((v : ι → ℝ) + t)
      have hS0 := sqn_nonneg ((v : ι → ℝ) + t)
      have hS : τ ^ 2 * s ^ 2 * n < S := by
        have h0 : 0 ≤ τ * s * √n := by positivity
        have := mul_self_lt_mul_self h0 h
        rw [mul_self_sqrt hS0] at this
        have hn : √(n : ℝ) * √n = n := mul_self_sqrt (Nat.cast_nonneg _)
        have e : τ * s * √n * (τ * s * √n) = τ ^ 2 * s ^ 2 * n := by
          rw [show τ * s * √n * (τ * s * √n) = τ ^ 2 * s ^ 2 * (√n * √n) by ring, hn]
        linarith
      rw [rhoR, rhoR, ← exp_add]
      refine exp_le_exp.2 ?_
      have hs2 : 0 < s ^ 2 := by positivity
      have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
      rw [div_add_div _ _ (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (τ ^ 2 - 1) * (S - τ ^ 2 * s ^ 2 * n) := mul_nonneg (by linarith) (by linarith)
      rw [mul_pow]
      nlinarith [mul_pos hs2 hs2, mul_nonneg (mul_nonneg hs2.le hs2.le) this]
    · exact mul_nonneg (exp_pos _).le (rhoR_pos _ _).le
  have hsum1 : Summable fun v : Λ => (if τ * s * √n < √(sqNorm ((v : ι → ℝ) + t)) then
      rhoR s ((v : ι → ℝ) + t) else 0) := by
    refine (summable_lattice Λ hs (-t)).of_nonneg_of_le (fun v => by
      split_ifs <;> simp [(rhoR_pos _ _).le]) (fun v => ?_)
    rw [sub_neg_eq_add]
    split_ifs <;> simp [(rhoR_pos _ _).le]
  have hsum2 := (summable_lattice Λ hτs (-t)).mul_left q
  calc _ ≤ ∑' v : Λ, q * rhoR (τ * s) ((v : ι → ℝ) - (-t)) :=
        hsum1.tsum_le_tsum hpt hsum2
    _ = q * ∑' v : Λ, rhoR (τ * s) ((v : ι → ℝ) - (-t)) := tsum_mul_left
    _ ≤ q * (τ ^ n * ∑' v : Λ, rhoR s ((v : ι → ℝ) - 0)) :=
        mul_le_mul_of_nonneg_left (rho_scaled_le Λ hs hτ (-t)) (exp_pos _).le
    _ = (∑' v : Λ, rhoR s (v : ι → ℝ)) * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ n := by
        rw [sqrt_tail_base (by linarith), mul_pow, ← exp_nat_mul]
        simp only [sub_zero, q]
        rw [show (n : ℝ) * ((1 - τ ^ 2) / 2) = -(n * (τ ^ 2 - 1)) / 2 by ring]
        ring

/-- **Lemma 2 (unnormalised version of [ADRS15, Lem. 2]).** For every full-rank lattice
`Λ ⊆ ℝ^ι`, `s > 0`, shift `t ∈ ℝ^ι` and `τ ≥ 1`, for `z ← D_{Λ+t,s}`,
`Pr[‖z‖₂ > τ s √n] ≤ ρ_s(Λ)/ρ_s(Λ + t) · (√(e^{1-τ²} τ²))^n`. The probability is the mass of the
tail divided by `ρ_s(Λ + t)`. -/
theorem lemma2 {s τ : ℝ} (hs : 0 < s) (hτ : 1 ≤ τ) (t : ι → ℝ) :
    (∑' v : Λ, (if τ * s * √(Fintype.card ι) < √(sqNorm ((v : ι → ℝ) + t)) then
        rhoR s ((v : ι → ℝ) + t) else 0)) / ∑' v : Λ, rhoR s ((v : ι → ℝ) + t) ≤
      (∑' v : Λ, rhoR s (v : ι → ℝ)) / (∑' v : Λ, rhoR s ((v : ι → ℝ) + t)) *
        (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ Fintype.card ι := by
  classical
  have hpos : 0 < ∑' v : Λ, rhoR s ((v : ι → ℝ) + t) := by
    have h := summable_lattice Λ hs (-t)
    simp only [sub_neg_eq_add] at h
    exact h.tsum_pos (fun v => (rhoR_pos _ _).le) 0 (rhoR_pos _ _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (tail_mass_le Λ hs hτ t) hpos.le

end Falcon
