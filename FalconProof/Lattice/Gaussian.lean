import FalconProof.Lattice.Quotient

/-!
# Discrete Gaussians over `ℤ^ι` and Lemma 9

* `rho s x = exp(-‖x‖²/(2s²))`, the Gaussian function of Definition 6 (centre `0`).
* `summable_rho`: `ρ_s` is summable over `ℤ^ι` for any finite index type `ι`.
* `syndromeDist f s`: the distribution of the "syndrome" `f(e)` for `e ← D_{ℤ^ι, s}`, for any
  map `f : ℤ^ι → G` into a finite type. For `f(e) = A e mod q` this is the distribution
  `Q` of Lemma 9; for `f(u, v) = u + h·v mod q` it is the distribution of Corollary 2.
* `synd A`: the syndrome map `e ↦ A e mod q`. Lemma 9 is `lemma9` in `Lattice/Lemma9.lean`.
-/

open Finset Real

noncomputable section

namespace Falcon

/-! ### One-dimensional Gaussian weights -/

/-- `exp(-n²/(2s²))` for `n : ℤ`. -/
def rho1 (s : ℝ) (n : ℤ) : ℝ := exp (-(n : ℝ) ^ 2 / (2 * s ^ 2))

lemma rho1_pos (s : ℝ) (n : ℤ) : 0 < rho1 s n := exp_pos _

theorem summable_rho1 {s : ℝ} (hs : 0 < s) : Summable (rho1 s) := by
  -- `rho1 s n = ‖θ-term(n, 0, i τ)‖` with `τ = 1/(2π s²)`
  set τ : ℝ := 1 / (2 * π * s ^ 2)
  have hτ : 0 < (Complex.I * τ).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    positivity
  have h := ((summable_jacobiTheta₂_term_iff 0 (Complex.I * τ)).2 hτ).norm
  refine h.congr fun n => ?_
  rw [norm_jacobiTheta₂_term, rho1]
  congr 1
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    one_mul, zero_add, Complex.zero_im, mul_zero, sub_zero, τ]
  field_simp

/-! ### Gaussians over `ℤ^ι` -/

variable {ι : Type*} [Fintype ι]

/-- The Gaussian function `ρ_s(x) = exp(-‖x‖²/(2s²))` on `ℤ^ι` (Definition 6, centre `0`). -/
def rho (s : ℝ) (x : ι → ℤ) : ℝ := exp (-(∑ i, ((x i : ℝ)) ^ 2) / (2 * s ^ 2))

lemma rho_pos (s : ℝ) (x : ι → ℤ) : 0 < rho s x := exp_pos _

lemma rho_eq_prod (s : ℝ) (x : ι → ℤ) : rho s x = ∏ i, rho1 s (x i) := by
  simp only [rho, rho1]
  rw [← exp_sum]
  congr 1
  rw [neg_div, sum_div, ← sum_neg_distrib]
  simp [neg_div]

/-- Summability of `∏ i, f (x i)` over `Fin m → ℤ` for nonnegative summable `f`. -/
lemma summable_prod_fin {f : ℤ → ℝ} (hf : Summable f) (hf0 : ∀ n, 0 ≤ f n) :
    ∀ m : ℕ, Summable fun x : Fin m → ℤ => ∏ i, f (x i)
  | 0 => Summable.of_finite
  | m + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).summable_iff]
    have hm := summable_prod_fin hf hf0 m
    have := hf.mul_of_nonneg hm hf0 fun x => prod_nonneg fun i _ => hf0 _
    refine this.congr fun ⟨a, v⟩ => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem summable_rho {s : ℝ} (hs : 0 < s) : Summable (rho (ι := ι) s) := by
  set e := Fintype.equivFin ι
  have hfin := summable_prod_fin (summable_rho1 hs) (fun n => (rho1_pos s n).le)
    (Fintype.card ι)
  rw [← (e.arrowCongr (Equiv.refl ℤ)).symm.summable_iff]
  refine hfin.congr fun x => ?_
  simp only [Function.comp_apply, rho_eq_prod]
  exact (Fintype.prod_equiv e _ _ fun i => by simp [Equiv.arrowCongr]).symm

lemma tsum_rho_pos {s : ℝ} (hs : 0 < s) : 0 < ∑' x : ι → ℤ, rho s x :=
  (summable_rho hs).tsum_pos (fun x => (rho_pos s x).le) 0 (rho_pos s 0)

/-! ### Syndrome distributions -/

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Gaussian mass of the fibre `f⁻¹(u)`, i.e. `ρ_s(Λ⊥ + t)` for any `t` with `f t = u`. -/
def fibreMass (f : (ι → ℤ) → G) (s : ℝ) (u : G) : ℝ :=
  ∑' x, if f x = u then rho s x else 0

omit [Fintype G] in
lemma fibreMass_nonneg (f : (ι → ℤ) → G) (s : ℝ) (u : G) : 0 ≤ fibreMass f s u :=
  tsum_nonneg fun x => by split_ifs <;> simp [(rho_pos s x).le]

omit [Fintype G] in
lemma summable_fibre {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → G) (u : G) :
    Summable fun x => if f x = u then rho s x else 0 :=
  (summable_rho hs).of_nonneg_of_le (fun x => by split_ifs <;> simp [(rho_pos s x).le])
    (fun x => by split_ifs <;> simp [(rho_pos s x).le])

/-- The fibre masses partition the total mass: `∑ᵤ ρ_s(f⁻¹ u) = ρ_s(ℤ^ι)`. -/
theorem sum_fibreMass {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → G) :
    ∑ u : G, fibreMass f s u = ∑' x : ι → ℤ, rho s x := by
  unfold fibreMass
  rw [← Summable.tsum_finsetSum fun u _ => summable_fibre hs f u]
  congr 1; ext x
  simp

/-- Distribution of `f(e)` for `e ← D_{ℤ^ι, s}`. -/
def syndromeDist {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → G) : FinDist G :=
  FinDist.normalize (fibreMass f s) (fibreMass_nonneg f s)
    (by rw [sum_fibreMass hs]; exact tsum_rho_pos hs)

lemma syndromeDist_apply {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → G) (u : G) :
    syndromeDist hs f u = fibreMass f s u / ∑' x : ι → ℤ, rho s x := by
  change fibreMass f s u / ∑ u' : G, fibreMass f s u' = _
  rw [sum_fibreMass hs]

omit [Fintype G] in
lemma fibreMass_comp_equiv {G' : Type*} [DecidableEq G'] (e : G ≃ G') (f : (ι → ℤ) → G) (s : ℝ)
    (u : G) : fibreMass (e ∘ f) s (e u) = fibreMass f s u := by
  simp [fibreMass, e.apply_eq_iff_eq]

/-- Relabelling the syndromes by a bijection `e` does not change `R_a(U ‖ Q)`. -/
lemma prenyi_uniform_syndromeDist_equiv [Nonempty G] {G' : Type*} [Fintype G'] [DecidableEq G']
    [Nonempty G'] (e : G ≃ G') {s : ℝ} (hs : 0 < s) (f : (ι → ℤ) → G) (a : ℝ) :
    prenyi a (FinDist.uniform G').toPMF (syndromeDist hs (e ∘ f)).toPMF =
      prenyi a (FinDist.uniform G).toPMF (syndromeDist hs f).toPMF := by
  refine prenyi_congr_equiv e _ _ _ _ (fun u => ?_) (fun u => ?_)
  · simp only [FinDist.toPMF, PMF.ofFintype_apply]
    change ENNReal.ofReal (1 / (Fintype.card G' : ℝ)) = ENNReal.ofReal (1 / (Fintype.card G : ℝ))
    rw [Fintype.card_congr e]
  · simp only [FinDist.toPMF, PMF.ofFintype_apply]
    rw [syndromeDist_apply, syndromeDist_apply, fibreMass_comp_equiv]

/-- The syndrome map `e ↦ A e mod q` of a matrix `A ∈ ℤ_q^{n×m}`. -/
def synd {n q : ℕ} (A : Matrix (Fin n) ι (ZMod q)) (e : ι → ℤ) : Fin n → ZMod q :=
  Matrix.mulVec A fun i => (e i : ZMod q)

end Falcon
