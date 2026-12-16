import FalconProof.Cited.LatticeGauss
import FalconProof.Cited.MR04

/-!
# [GPV08, Lemma 3.1]: the smoothing parameter and the Gram–Schmidt norm

For a full-rank lattice `Λ ⊆ ℝ^ι` and linearly independent `b_1, …, b_m ∈ Λ` with `m = |ι|`
(for instance a basis of `Λ`), with Gram–Schmidt vectors `b̃_j` and `‖B̃‖ = max_j ‖b̃_j‖₂`:
`η_ε(Λ) ≤ ‖B̃‖ · η_ε(ℤ^m)` for every `ε > 0` (`gpv08_lemma31`). The smoothing parameters are the
paper's scaled ones (`smoothingL`, `smoothingZn`: the least `s > 0` with
`ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε`).

* `tri_sum_le`: for a lower-triangular `A` with positive diagonal and `Y(c)` solving
  `c = A Y(c)` on `ℤ^m`, `Σ_{c ∈ ℤ^m} Π_j exp(-Y(c)_j²/(2r²)) ≤ Π_j ρ_{r A_{jj}}(ℤ)`.
* `smoothingZn_eq_of_card`: `η_ε(ℤ^ι)` depends only on `|ι|`.

Section 4.1 derives `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS` and from it `s ≥ η_ε(Λ_{h,q})` by
[GPV08, Lemma 3.1]; Corollary 2 uses the second. With Lemma 3 (`Λ(B_{f,g}) = Λ_{h,q}`) and
`gsNormM_eq_natCol` (`Sampler/GSNorm.lean`), `gpv08_lemma31` gives this step
(`smoothingL_ntruLat_le`, `Instance/Smoothing.lean`).
-/

open Real Finset InnerProductSpace

noncomputable section

namespace Falcon

/-! ### Sums over `ℤ^m` of a Gaussian in triangular coordinates -/

section Triangular

/-- Uniqueness for a lower-triangular system with nonzero diagonal: if `Σ_l A_{jl} y_l` and
`Σ_l A_{jl} y'_l` agree for all `j ≤ j₀`, then `y_j = y'_j` for all `j ≤ j₀`. -/
lemma tri_eq {m : ℕ} (A : Fin m → Fin m → ℝ) (hA0 : ∀ j l, j < l → A j l = 0)
    (hAd : ∀ j, A j j ≠ 0) (y y' : Fin m → ℝ) (j₀ : Fin m)
    (h : ∀ j ≤ j₀, ∑ l, A j l * y l = ∑ l, A j l * y' l) : ∀ j ≤ j₀, y j = y' j := by
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
    intro hj
    have hs : ∑ l, A j l * (y l - y' l) = A j j * (y j - y' j) := by
      refine Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)
      rcases lt_or_gt_of_ne hl with hlt | hgt
      · rw [ih l hlt (hlt.le.trans hj), sub_self, mul_zero]
      · rw [hA0 j l hgt, zero_mul]
    have h0 : ∑ l, A j l * (y l - y' l) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, h j hj, sub_self]
    rw [hs] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hAd j))

/-- **The Gaussian mass of `ℤ^m` in triangular coordinates.** Let `A` be lower triangular with
positive diagonal `g`, and let `Y(c)` solve `c_j = Σ_l A_{jl} Y(c)_l` for every `c ∈ ℤ^m`. Then
`Σ_{c ∈ ℤ^m} Π_j exp(-Y(c)_j²/(2r²)) ≤ Π_j ρ_{r g_j}(ℤ)`. Summing over `c_m` first, the last
factor is `ρ_{r g_m, t}(ℤ)` for a centre `t` that depends only on `c_1, …, c_{m-1}`, and
`ρ_{σ, t}(ℤ) ≤ ρ_σ(ℤ)` (`rhoZ_le_rhoZ_zero`). -/
theorem tri_sum_le {r : ℝ} (hr : 0 < r) : ∀ (m : ℕ) (A : Fin m → Fin m → ℝ),
    (∀ j l, j < l → A j l = 0) → (∀ j, 0 < A j j) →
    ∀ (Y : (Fin m → ℤ) → Fin m → ℝ), (∀ c j, (c j : ℝ) = ∑ l, A j l * Y c l) →
      ∑' c : Fin m → ℤ, ∏ j, ENNReal.ofReal (exp (-(Y c j) ^ 2 / (2 * r ^ 2))) ≤
        ∏ j, ENNReal.ofReal (rhoZ (r * A j j) 0)
  | 0, A, _, _, Y, _ => by
    rw [tsum_fintype, Fintype.sum_unique]
    simp
  | m + 1, A, hA0, hAd, Y, hY => by
    set A' : Fin m → Fin m → ℝ := fun i l => A i.castSucc l.castSucc
    set Y' : (Fin m → ℤ) → Fin m → ℝ := fun c' i => Y (Fin.snoc c' 0) i.castSucc
    -- `Y(snoc c' z)_i` does not depend on `z` for `i < m`
    have hdep : ∀ c' (z : ℤ) (i : Fin m), Y (Fin.snoc c' z) i.castSucc = Y' c' i := by
      intro c' z i
      refine tri_eq A hA0 (fun j => (hAd j).ne') _ _ i.castSucc (fun j hj => ?_) _ le_rfl
      rw [← hY, ← hY]
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_le_of_lt hj
        (Fin.castSucc_lt_last i)))
      simp only [Fin.snoc_castSucc]
    have hY' : ∀ c' i, (c' i : ℝ) = ∑ l, A' i l * Y' c' l := by
      intro c' i
      have := hY (Fin.snoc c' 0) i.castSucc
      rw [Fin.sum_univ_castSucc, hA0 _ _ (Fin.castSucc_lt_last i), zero_mul, add_zero,
        Fin.snoc_castSucc] at this
      exact this
    have ih := tri_sum_le hr m A' (fun j l h => hA0 _ _ (Fin.castSucc_lt_castSucc_iff.2 h))
      (fun j => hAd _) Y' hY'
    -- the last coordinate: `g Y_m = c_m - t(c')`
    set g := A (Fin.last m) (Fin.last m)
    set t : (Fin m → ℤ) → ℝ := fun c' => ∑ i, A (Fin.last m) i.castSucc * Y' c' i
    have hlast : ∀ c' (z : ℤ), Y (Fin.snoc c' z) (Fin.last m) = (z - t c') / g := by
      intro c' z
      have := hY (Fin.snoc c' z) (Fin.last m)
      rw [Fin.sum_univ_castSucc, Fin.snoc_last] at this
      simp only [hdep] at this
      rw [eq_div_iff (hAd (Fin.last m)).ne']
      simp only [t]
      linarith
    have hrho : ∀ c' (z : ℤ), exp (-(Y (Fin.snoc c' z) (Fin.last m)) ^ 2 / (2 * r ^ 2)) =
        rhoC (r * g) (t c') z := by
      intro c' z
      rw [hlast, rhoC]
      congr 1
      have := (hAd (Fin.last m)).ne'
      field_simp
    have hP : ∀ c' (z : ℤ), ∏ j, ENNReal.ofReal (exp (-(Y (Fin.snoc c' z) j) ^ 2 / (2 * r ^ 2)))
        = (∏ i, ENNReal.ofReal (exp (-(Y' c' i) ^ 2 / (2 * r ^ 2)))) *
          ENNReal.ofReal (rhoC (r * g) (t c') z) := by
      intro c' z
      rw [Fin.prod_univ_castSucc, hrho]
      simp only [hdep]
    have hrg : 0 < r * g := mul_pos hr (hAd _)
    calc ∑' c : Fin (m + 1) → ℤ, ∏ j, ENNReal.ofReal (exp (-(Y c j) ^ 2 / (2 * r ^ 2)))
        = ∑' p : ℤ × (Fin m → ℤ), ∏ j, ENNReal.ofReal
            (exp (-(Y (Fin.snoc p.2 p.1) j) ^ 2 / (2 * r ^ 2))) :=
          ((Fin.snocEquiv fun _ => ℤ).tsum_eq _).symm
      _ = ∑' c' : Fin m → ℤ, ∑' z : ℤ, (∏ i, ENNReal.ofReal (exp (-(Y' c' i) ^ 2 / (2 * r ^ 2))))
            * ENNReal.ofReal (rhoC (r * g) (t c') z) := by
          rw [ENNReal.tsum_prod (f := fun (z : ℤ) (c' : Fin m → ℤ) => ∏ j, ENNReal.ofReal
            (exp (-(Y (Fin.snoc c' z) j) ^ 2 / (2 * r ^ 2)))), ENNReal.tsum_comm]
          simp only [hP]
      _ = ∑' c' : Fin m → ℤ, (∏ i, ENNReal.ofReal (exp (-(Y' c' i) ^ 2 / (2 * r ^ 2)))) *
            ENNReal.ofReal (rhoZ (r * g) (t c')) := by
          refine tsum_congr fun c' => ?_
          rw [ENNReal.tsum_mul_left, rhoZ, ENNReal.ofReal_tsum_of_nonneg
            (fun z => (rhoC_pos _ _ z).le) (summable_rhoC hrg _)]
      _ ≤ ∑' c' : Fin m → ℤ, (∏ i, ENNReal.ofReal (exp (-(Y' c' i) ^ 2 / (2 * r ^ 2)))) *
            ENNReal.ofReal (rhoZ (r * g) 0) :=
          ENNReal.tsum_le_tsum fun c' => mul_le_mul_right
            (ENNReal.ofReal_le_ofReal (rhoZ_le_rhoZ_zero hrg _)) _
      _ = (∑' c' : Fin m → ℤ, ∏ i, ENNReal.ofReal (exp (-(Y' c' i) ^ 2 / (2 * r ^ 2)))) *
            ENNReal.ofReal (rhoZ (r * g) 0) := ENNReal.tsum_mul_right
      _ ≤ (∏ i, ENNReal.ofReal (rhoZ (r * A' i i) 0)) * ENNReal.ofReal (rhoZ (r * g) 0) :=
          mul_le_mul_left ih _
      _ = ∏ j, ENNReal.ofReal (rhoZ (r * A j j) 0) :=
          (Fin.prod_univ_castSucc fun j => ENNReal.ofReal (rhoZ (r * A j j) 0)).symm

end Triangular


/-! ### [GPV08, Lemma 3.1] -/

/-- `η_ε(ℤ^ι)` depends only on `|ι|`. -/
lemma smoothingZn_eq_of_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : Fintype.card ι = Fintype.card κ) (ε : ℝ) : smoothingZn ι ε = smoothingZn κ ε := by
  unfold smoothingZn
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hs, hd⟩; exact ⟨hs, by rwa [dualMass_eq hs, ← h, ← dualMass_eq hs]⟩
  · rintro ⟨hs, hd⟩; exact ⟨hs, by rwa [dualMass_eq hs, h, ← dualMass_eq hs]⟩

/-- `ρ_σ(ℤ)` is monotone in `σ > 0`. -/
lemma rhoZ_zero_mono {σ σ' : ℝ} (hσ : 0 < σ) (hσσ' : σ ≤ σ') : rhoZ σ 0 ≤ rhoZ σ' 0 := by
  refine (summable_rhoC hσ 0).tsum_le_tsum (fun x => ?_) (summable_rhoC (hσ.trans_le hσσ') 0)
  refine exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (by nlinarith [pow_le_pow_left₀ hσ.le hσσ' 2])

/-- `ρ_{1/(2πs)}(ℤ) = θ(s)`. -/
lemma rhoZ_dual_eq_thetaZ (s : ℝ) : rhoZ (1 / (2 * π * s)) 0 = thetaZ s := by
  unfold rhoZ thetaZ
  refine tsum_congr fun x => ?_
  rw [rhoC, rho1, sub_zero]

section GPV

variable {ι : Type} [Fintype ι]

/-- `⟨b̃_j, b_j⟩ = ‖b̃_j‖₂²`. -/
lemma inner_gramSchmidt_self_eq {m : ℕ} (b : Fin m → EuclideanSpace ℝ ι) (j : Fin m) :
    inner ℝ (gramSchmidt ℝ b j) (b j) = ‖gramSchmidt ℝ b j‖ ^ 2 := by
  conv_lhs => rw [gramSchmidt_def'' ℝ b j]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  rw [Finset.sum_eq_zero fun i hi => by
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_lt (Finset.mem_Iio.1 hi)).symm,
      mul_zero]]
  rw [add_zero]

/-- **[GPV08, Lemma 3.1]** (in the form `η_ε(Λ) ≤ ‖B̃‖ · η_ε(ℤⁿ)`, with the paper's scaled
smoothing parameter). Let `Λ ⊆ ℝ^ι` be a full-rank lattice and `b_1, …, b_m ∈ Λ` linearly
independent with `m = |ι|` (for instance a basis of `Λ`), with Gram–Schmidt vectors `b̃_j`
(Mathlib's `gramSchmidt`) and `‖B̃‖ = max_j ‖b̃_j‖₂`. Then for every `ε > 0`,
`η_ε(Λ) ≤ ‖B̃‖ · η_ε(ℤ^m)`.

Proof: for `w ∈ Λ*` let `c_j = ⟨w, b_j⟩ ∈ ℤ`, and write `w` in the orthonormal basis
`u_j = b̃_j/‖b̃_j‖₂`, `y_j = ⟨w, u_j⟩`. Then `c_j = ‖b̃_j‖₂ y_j + Σ_{l<j} ⟨u_l, b_j⟩ y_l`, so
`w ↦ c` is injective and `‖w‖₂² = Σ_j y_j²` with `y_j = (c_j - t_j)/‖b̃_j‖₂`, where `t_j` depends
only on `c_1, …, c_{j-1}`. Summing over `c_m, c_{m-1}, …` in turn (`tri_sum_le`) gives
`ρ_{1/(2πs)}(Λ*) ≤ Π_j ρ_{‖b̃_j‖₂/(2πs)}(ℤ) ≤ ρ_{‖B̃‖/(2πs)}(ℤ)^m = ρ_{1/(2π s/‖B̃‖)}(ℤ^m)`,
hence `ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ρ_{1/(2π s/‖B̃‖)}(ℤ^m ∖ {0})`. -/
theorem gpv08_lemma31 (Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {m : ℕ} (b : Fin m → EuclideanSpace ℝ ι) (hli : LinearIndependent ℝ b)
    (hm : Fintype.card ι = m) (hb : ∀ j, (b j).ofLp ∈ Λ) {ε : ℝ} (hε : 0 < ε) :
    smoothingL Λ ε ≤ (⨆ j, ‖gramSchmidt ℝ b j‖) * smoothingZn (Fin m) ε := by
  classical
  set G := ⨆ j, ‖gramSchmidt ℝ b j‖
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin m) := by
    rw [finrank_euclideanSpace, hm, Fintype.card_fin]
  set u := gramSchmidtOrthonormalBasis hfin b
  set g : Fin m → ℝ := fun j => ‖gramSchmidt ℝ b j‖
  have hg : ∀ j, 0 < g j := fun j => norm_pos_iff.2 (gramSchmidt_ne_zero j hli)
  have hgG : ∀ j, g j ≤ G := fun j => le_ciSup (Set.finite_range _).bddAbove j
  have hG0 : 0 ≤ G := Real.iSup_nonneg fun j => norm_nonneg _
  -- the triangular coefficients `A_{jl} = ⟨u_l, b_j⟩`
  set A : Fin m → Fin m → ℝ := fun j l => inner ℝ (u l) (b j)
  have hA0 : ∀ j l, j < l → A j l = 0 := fun j l h =>
    gramSchmidtOrthonormalBasis_inv_triangular hfin b h
  have hAd : ∀ j, A j j = g j := fun j => by
    have hne : gramSchmidtNormed ℝ b j ≠ 0 := by
      rw [← norm_ne_zero_iff, gramSchmidtNormed_unit_length j hli]; exact one_ne_zero
    simp only [A, u, gramSchmidtOrthonormalBasis_apply hfin hne, gramSchmidtNormed,
      real_inner_smul_left, inner_gramSchmidt_self_eq, g]
    have := (hg j).ne'
    simp only [RCLike.ofReal_real_eq_id, id]
    field_simp
  have hinner : ∀ x j, inner ℝ x (b j) = ∑ l, A j l * inner ℝ x (u l) := fun x j => by
    rw [← u.sum_inner_mul_inner x (b j)]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hnorm : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 = ∑ l, inner ℝ x (u l) ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, ← u.sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm (u l) x, sq]
  -- `Φ x = (⟨x, b_j⟩)_j` is a linear bijection
  set Φ : EuclideanSpace ℝ ι →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x j => inner ℝ x (b j)
      map_add' := fun x y => funext fun j => inner_add_left x y (b j)
      map_smul' := fun a x => funext fun j => real_inner_smul_left x (b j) a }
  have hΦ : Function.Injective Φ := by
    intro x x' hxx'
    have hy := tri_eq A hA0 (fun j => (hAd j ▸ hg j).ne') (fun l => inner ℝ x (u l))
      (fun l => inner ℝ x' (u l))
    have hall : ∀ l, inner ℝ (x - x') (u l) = 0 := by
      intro l
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact absurd l.isLt (by omega)
      have h := hy ⟨m - 1, by omega⟩ (fun j _ => by
        rw [← hinner, ← hinner]; exact congrFun hxx' j) l (Fin.le_def.2 (by simp; omega))
      rw [inner_sub_left, h, sub_self]
    have : ‖x - x'‖ ^ 2 = 0 := by rw [hnorm]; simp [hall]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  set Φe := LinearMap.linearEquivOfInjective Φ hΦ
    (by rw [hfin, Module.finrank_fin_fun, Fintype.card_fin])
  -- the coordinates `Y(c)_l = ⟨Φ⁻¹(c), u_l⟩`
  set Y : (Fin m → ℤ) → Fin m → ℝ := fun c l => inner ℝ (Φe.symm fun j => (c j : ℝ)) (u l)
  have hY : ∀ c j, (c j : ℝ) = ∑ l, A j l * Y c l := fun c j => by
    have h := congrFun (Φe.apply_symm_apply fun j => (c j : ℝ)) j
    rw [← h]
    exact hinner _ j
  -- the integer coordinates `c_j = ⟨w, b_j⟩` of `w ∈ Λ*`
  set cw : dualLat Λ → (Fin m → ℤ) := fun w j => ⌊(w : ι → ℝ) ⬝ᵥ (b j).ofLp⌋
  have hcw : ∀ (w : dualLat Λ) j, ((cw w j : ℤ) : ℝ) = (w : ι → ℝ) ⬝ᵥ (b j).ofLp := by
    intro w j
    obtain ⟨k, hk⟩ := w.2 _ (hb j)
    simp [cw, hk]
  have hΦw : ∀ w : dualLat Λ, Φe.symm (fun j => (cw w j : ℝ)) = WithLp.toLp 2 (w : ι → ℝ) := by
    intro w
    apply Φe.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    rw [hcw]
    change _ = inner ℝ (WithLp.toLp 2 (w : ι → ℝ)) (b j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hcw_inj : Function.Injective cw := by
    intro w w' h
    have := hΦw w
    rw [h, hΦw w'] at this
    exact Subtype.ext (WithLp.toLp_injective 2 this).symm
  -- `ρ_r(w) = Π_l exp(-Y(c(w))_l²/(2r²))`
  have hrho : ∀ (r : ℝ) (w : dualLat Λ), ENNReal.ofReal (rhoR r (w : ι → ℝ)) =
      ∏ l, ENNReal.ofReal (exp (-(Y (cw w) l) ^ 2 / (2 * r ^ 2))) := by
    intro r w
    rw [← ENNReal.ofReal_prod_of_nonneg fun l _ => (exp_pos _).le, ← Real.exp_sum, rhoR]
    congr 2
    simp only [Y, hΦw]
    rw [sqNorm, ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (w : ι → ℝ)), hnorm]
    simp only [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
  -- `ρ_{1/(2πs)}(Λ*) ≤ Π_j ρ_{‖b̃_j‖/(2πs)}(ℤ)`
  have hmass : ∀ s, 0 < s → ∑' w : dualLat Λ, ENNReal.ofReal (rhoR (1 / (2 * π * s)) (w : ι → ℝ))
      ≤ ∏ j, ENNReal.ofReal (rhoZ (1 / (2 * π * s) * g j) 0) := by
    intro s hs
    have hr : 0 < 1 / (2 * π * s) := by positivity
    simp only [hrho]
    refine (ENNReal.tsum_comp_le_tsum_of_injective hcw_inj
      (fun c => ∏ l, ENNReal.ofReal (exp (-(Y c l) ^ 2 / (2 * (1 / (2 * π * s)) ^ 2))))).trans ?_
    have := tri_sum_le hr m A hA0 (fun j => hAd j ▸ hg j) Y hY
    simpa only [hAd] using this
  -- `ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε` for every `s > 0` with `‖B̃‖ · η_ε(ℤ^m) ≤ s`
  have hdual : ∀ s, 0 < s → G * smoothingZn (Fin m) ε ≤ s → dualMassL Λ s ≤ ε := by
    intro s hs hGs
    set r := 1 / (2 * π * s)
    have hr : 0 < r := by positivity
    -- `Π_j ρ_{r ‖b̃_j‖₂}(ℤ) ≤ ρ_{r ‖B̃‖}(ℤ)^m = θ(s/‖B̃‖)^m ≤ 1 + ε`
    have hprod : ∏ j, rhoZ (r * g j) 0 ≤ 1 + ε := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0; simp only [Finset.univ_eq_empty, Finset.prod_empty]; linarith
      have hGpos : 0 < G := (hg ⟨0, hpos⟩).trans_le (hgG _)
      have hle : ∏ j, rhoZ (r * g j) 0 ≤ rhoZ (r * G) 0 ^ m := by
        calc ∏ j, rhoZ (r * g j) 0 ≤ ∏ _j : Fin m, rhoZ (r * G) 0 :=
              Finset.prod_le_prod₀ (fun j _ => (rhoZ_pos (mul_pos hr (hg j)) 0).le)
                fun j _ => rhoZ_zero_mono (mul_pos hr (hg j))
                  (mul_le_mul_of_nonneg_left (hgG j) hr.le)
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hθ : rhoZ (r * G) 0 = thetaZ (s / G) := by
        rw [← rhoZ_dual_eq_thetaZ]
        congr 1
        simp only [r]
        field_simp
      have hd : dualMass (Fin m) (s / G) ≤ ε := (smoothingZn_le_iff hε (div_pos hs hGpos)).1
        (by rw [le_div_iff₀ hGpos, mul_comm]; exact hGs)
      rw [dualMass_eq (div_pos hs hGpos), Fintype.card_fin] at hd
      rw [hθ] at hle
      linarith
    by_cases hS : Summable fun w : dualLat Λ =>
        if (w : ι → ℝ) = 0 then (0 : ℝ) else rhoR r (w : ι → ℝ)
    · have htot := hmass s hs
      rw [show 1 / (2 * π * s) = r from rfl] at htot
      rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => (rhoZ_pos (mul_pos hr (hg j)) 0).le] at htot
      have h0 : (0 : ι → ℝ) ∈ dualLat Λ := fun v _ => ⟨0, by simp⟩
      rw [ENNReal.tsum_eq_add_tsum_ite (⟨0, h0⟩ : dualLat Λ)] at htot
      have h2 : 1 + ENNReal.ofReal (dualMassL Λ s) ≤ ENNReal.ofReal (1 + ε) := by
        refine le_trans (le_of_eq ?_) (htot.trans (ENNReal.ofReal_le_ofReal hprod))
        congr 1
        · simp [rhoR, sqNorm]
        · rw [dualMassL, ENNReal.ofReal_tsum_of_nonneg (fun w => by
            split_ifs <;> simp [(rhoR_pos _ _).le]) hS]
          refine tsum_congr fun w => ?_
          by_cases hw : (w : ι → ℝ) = 0
          · have hw' : w = ⟨0, h0⟩ := Subtype.ext hw
            rw [ite_eq_left hw', ite_eq_left hw, ENNReal.ofReal_zero]
          · have hw' : w ≠ ⟨0, h0⟩ := fun h => hw (congrArg Subtype.val h)
            rw [ite_eq_right hw', ite_eq_right hw]
      rw [ENNReal.ofReal_add zero_le_one hε.le, ENNReal.ofReal_one,
        ENNReal.add_le_add_iff_left ENNReal.one_ne_top] at h2
      exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h2
    · rw [dualMassL, tsum_eq_zero_of_not_summable hS]
      exact hε.le
  -- `η_ε(Λ) ≤ ‖B̃‖ · η_ε(ℤ^m)`
  rcases (mul_nonneg hG0 (smoothingZn_nonneg (ι := Fin m) ε)).lt_or_eq with hpos | hzero
  · exact (smoothingL_le_iff Λ hε hpos).2 (hdual _ hpos le_rfl)
  · rw [← hzero]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    exact (smoothingL_le_iff Λ hε hδ).2 (hdual δ hδ (by rw [← hzero]; exact hδ.le))

end GPV

end Falcon
