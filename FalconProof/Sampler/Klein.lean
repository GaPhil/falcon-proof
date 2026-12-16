import FalconProof.Sampler.GaussZ
import FalconProof.Renyi.RelErr
import FalconProof.Cited.MR04

/-!
# The Klein sampler (Section F.2: Algorithm 1, Lemmas 17–20)

A basis `B ∈ ℝ^{ι × n}` (columns `b_j`) has the Gram–Schmidt decomposition `B = B̃ L`, where the
columns `b̃_j` of `B̃` are orthogonal and `L` is unit upper triangular. We write
`colSq B̃ j = ‖b̃_j‖₂²`, `s_j = s/‖b̃_j‖₂` (`sj`), `ρ_s(x) = exp(-‖x‖₂²/(2s²))` on `ℝ^ι` (`rhoR`)
and `‖B‖_GS = max_j ‖b̃_j‖₂` (`gsNorm`).

* `seqSmp`: sample `z_j ← D_{ℤ, s_j, c_j(z)}` for `j = n, …, 1`, where the centre `c_j(z)` depends
  only on the coordinates sampled before. `seqSmp_apply` is the product formula used in the proofs
  of Lemmas 17 and 19.
* `lemma17` (**Lemma 17**): sampling each coordinate independently from `D_{ℤ b̃_j, s, t_j b̃_j}`
  (`isoSmp`) gives `D_{Λ(B̃), s, B̃ t}`, written on the coefficient vector `z`. The step of its
  proof that Lemmas 19 and 22 use is `rhoR_mulVec_orth`: `∏_j ρ_s(x_j b̃_j) = ρ_s(Σ_j x_j b̃_j)`.
* `klein` (**Algorithm 1**): `t'_j = t_j + Σ_{i>j} L_{ji}(t_i - z_i)` (`tPrime`),
  `z_j ← D_{ℤ, s_j, t'_j}`.
* `lemma18` (**Lemma 18**): `B(z - t) = B̃(z - t')`.
* `klein_apply`, `lemma19` (**Lemma 19**): `Klein(z) = ρ_s(B(t - z)) / ∏_j ρ_{s_j, t'_j}(ℤ)`.
* `lemma20` (**Lemma 20**): for `B ∈ ℝ^{ι × 2n}`, `ε ∈ (0, 1/4)`, `a ≥ 2` and
  `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS`, `R_a(Klein(t) ‖ D_{Λ(B), s, Bt}) ≤ 1 + 2aε²/(1-ε)²`, with
  `η_ε(ℤ^{2n}) = smoothingZn (Fin (2n)) ε`. The proof uses [MR04, Lemma 4.4]
  (`mr04_lemma44`) and the step `η_ε(ℤ^{2n}) ≥ η_{ε/2n}(ℤ)` (`lemma20_hη`).

The target `D_{Λ(B), s, Bt}` is written on coefficient vectors: `latGauss w` with
`w(z) = ρ_s(B(t - z))`, the image of the lattice Gaussian under the bijection `Bz ↦ z`.

The sandwich argument of the proofs of Lemmas 7 and 20 ("both distributions sum to one") is
`relErr_of_sandwich`, for samplers that are `Sandwiched` by their weights.
-/

open Real Finset
open scoped Matrix

noncomputable section

namespace Falcon

/-! ### The Gaussian function on `ℝ^ι` -/

section Rho

variable {ι : Type*} [Fintype ι]

/-- The squared ℓ₂ norm `‖x‖₂²`. -/
def sqNorm (x : ι → ℝ) : ℝ := ∑ r, x r ^ 2

/-- `ρ_s(x) = exp(-‖x‖₂²/(2s²))`. -/
def rhoR (s : ℝ) (x : ι → ℝ) : ℝ := exp (-sqNorm x / (2 * s ^ 2))

lemma rhoR_pos (s : ℝ) (x : ι → ℝ) : 0 < rhoR s x := exp_pos _

lemma rhoR_neg (s : ℝ) (x : ι → ℝ) : rhoR s (-x) = rhoR s x := by
  simp [rhoR, sqNorm]

end Rho

/-! ### Gram–Schmidt data -/

section GS

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- `‖b̃_j‖₂²` for the columns `b̃_j` of `B̃`. -/
def colSq (Bt : Matrix ι (Fin n) ℝ) (j : Fin n) : ℝ := ∑ r, Bt r j ^ 2

/-- The columns of `B̃` are orthogonal. -/
def OrthCols (Bt : Matrix ι (Fin n) ℝ) : Prop := ∀ i j, i ≠ j → ∑ r, Bt r i * Bt r j = 0

/-- `L` is unit upper triangular. -/
def UnitUpper (L : Matrix (Fin n) (Fin n) ℝ) : Prop := (∀ i, L i i = 1) ∧ ∀ i j, j < i → L i j = 0

/-- The Gram–Schmidt norm `‖B‖_GS = max_j ‖b̃_j‖₂` (Definition 7). -/
def gsNorm (Bt : Matrix ι (Fin n) ℝ) : ℝ := ⨆ j, √(colSq Bt j)

lemma sqrt_colSq_le_gsNorm (Bt : Matrix ι (Fin n) ℝ) (j : Fin n) : √(colSq Bt j) ≤ gsNorm Bt :=
  le_ciSup (f := fun j => √(colSq Bt j)) (Set.finite_range _).bddAbove j

variable {s : ℝ}

/-- `s_j = s / ‖b̃_j‖₂`, for `β j = ‖b̃_j‖₂²`. -/
def sj {κ : Type*} (β : κ → ℝ) (j : κ) : ℝ := s / Real.sqrt (β j)

lemma sj_pos {κ : Type*} (hs : 0 < s) (β : κ → ℝ) (hβ : ∀ j, 0 < β j) (j : κ) :
    0 < sj (s := s) β j :=
  div_pos hs (Real.sqrt_pos.2 (hβ j))

lemma sj_sq {κ : Type*} {β : κ → ℝ} (hβ : ∀ j, 0 < β j) (j : κ) :
    (sj (s := s) β j) ^ 2 = s ^ 2 / β j := by
  rw [sj, div_pow, Real.sq_sqrt (hβ j).le]

/-- `ρ_{s_j, c}(x) = ρ_s((x - c) b̃_j) = exp(-(x - c)² ‖b̃_j‖₂²/(2s²))`. -/
lemma rhoC_sj (hs : 0 < s) {κ : Type*} {β : κ → ℝ} (hβ : ∀ j, 0 < β j) (j : κ) (c : ℝ) (x : ℤ) :
    rhoC (sj (s := s) β j) c x = exp (-(((x : ℝ) - c) ^ 2 * β j) / (2 * s ^ 2)) := by
  rw [rhoC, sj_sq hβ]
  congr 1
  have := hβ j
  field_simp

/-- **Orthogonality step of Lemma 17**: for orthogonal columns,
`‖B̃ x‖₂² = Σ_j x_j² ‖b̃_j‖₂²`. -/
lemma sqNorm_mulVec_orth {Bt : Matrix ι (Fin n) ℝ} (hO : OrthCols Bt) (x : Fin n → ℝ) :
    sqNorm (Bt *ᵥ x) = ∑ j, x j ^ 2 * colSq Bt j := by
  have hsq : ∀ r, (∑ j, Bt r j * x j) ^ 2 = ∑ i, ∑ j, (Bt r i * x i) * (Bt r j * x j) :=
    fun r => by rw [sq, Finset.sum_mul_sum]
  simp only [sqNorm, Matrix.mulVec, dotProduct, hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [colSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  · intro j _ hji
    have h := hO i j (Ne.symm hji)
    calc ∑ r, Bt r i * x i * (Bt r j * x j) = x i * x j * ∑ r, Bt r i * Bt r j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = 0 := by rw [h, mul_zero]
  · simp

/-- **Lemma 17, numerator**: `∏_j ρ_{s_j, c_j}(z_j) = ∏_j ρ_s((z_j - c_j) b̃_j) = ρ_s(B̃(z - c))`
for orthogonal columns `b̃_j`. -/
lemma rhoR_mulVec_orth (hs : 0 < s) {Bt : Matrix ι (Fin n) ℝ} (hO : OrthCols Bt)
    (hpos : ∀ j, 0 < colSq Bt j) (c : Fin n → ℝ) (z : Fin n → ℤ) :
    ∏ j, rhoC (sj (s := s) (colSq Bt) j) (c j) (z j) = rhoR s (Bt *ᵥ fun j => (z j : ℝ) - c j) := by
  simp only [rhoC_sj hs hpos, ← Real.exp_sum, rhoR, sqNorm_mulVec_orth hO, Finset.sum_div,
    Finset.sum_neg_distrib, neg_div]

end GS

/-! ### Sequential sampling of the coordinates -/

section Seq

variable {n : ℕ} (sd : Fin n → ℝ) (cen : (Fin n → ℤ) → Fin n → ℝ)

/-- Sample `z_j ← D_{ℤ, sd_j, cen(z)_j}` for `j = n, …, 1`, where `z` holds the coordinates sampled
so far. `seqSmp sd cen j z` samples the coordinates `j - 1, …, 0` of `z` (0-indexed). -/
def seqSmp : ℕ → (Fin n → ℤ) → PMF (Fin n → ℤ)
  | 0, z => PMF.pure z
  | j + 1, z =>
    if h : j < n then
      (gaussZ (sd ⟨j, h⟩) (cen z ⟨j, h⟩)).bind fun a => seqSmp j (Function.update z ⟨j, h⟩ a)
    else seqSmp j z

/-- `cen(z)_j` depends only on the coordinates `z_i` with `i > j`. -/
def DepAbove : Prop := ∀ z z' j, (∀ i, j < i → z i = z' i) → cen z j = cen z' j

lemma filter_lt_succ (j : ℕ) (h : j < n) :
    univ.filter (fun i : Fin n => (i : ℕ) < j + 1) =
      insert ⟨j, h⟩ (univ.filter fun i : Fin n => (i : ℕ) < j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- **Product formula** (proofs of Lemmas 17 and 19): conditioned on the coordinates already
sampled, each coordinate is distributed as `D_{ℤ, sd_j, cen(z)_j}`. -/
lemma seqSmp_apply (hc : DepAbove cen) :
    ∀ j, j ≤ n → ∀ z₀ z : Fin n → ℤ, seqSmp sd cen j z₀ z =
      if ∀ i : Fin n, j ≤ (i : ℕ) → z i = z₀ i then
        ∏ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < j), gaussZ (sd i) (cen z i) (z i)
      else 0
  | 0, _, z₀, z => by
    have hf : univ.filter (fun i : Fin n => (i : ℕ) < 0) = ∅ := by
      ext i; simp
    rw [seqSmp, PMF.pure_apply, hf, Finset.prod_empty]
    by_cases h : z = z₀
    · rw [ite_eq_left h, ite_eq_left fun i _ => congrFun h i]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (funext fun i => h' i (Nat.zero_le _))]
  | j + 1, hj, z₀, z => by
    have h : j < n := hj
    rw [seqSmp, dite_eq_left h, PMF.bind_apply]
    set jj : Fin n := ⟨j, h⟩
    by_cases hz : ∀ i : Fin n, j + 1 ≤ (i : ℕ) → z i = z₀ i
    · rw [ite_eq_left hz, tsum_eq_single (z jj)]
      · rw [seqSmp_apply hc j h.le, ite_eq_left, filter_lt_succ j h, Finset.prod_insert]
        · congr 1
          refine congrArg (fun c => gaussZ (sd jj) c (z jj)) (hc _ _ _ fun i hi => ?_).symm
          exact hz i (by simp [jj, Fin.lt_def] at hi; omega)
        · simp
        · intro i hi
          by_cases hij : i = jj
          · rw [hij, Function.update_self]
          · rw [Function.update_of_ne hij]
            refine hz i ?_
            have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
            omega
      · intro a ha
        rw [seqSmp_apply hc j h.le, ite_eq_right, mul_zero]
        intro h'
        apply ha
        have := h' jj le_rfl
        rw [Function.update_self] at this
        exact this.symm
    · rw [ite_eq_right hz]
      refine ENNReal.tsum_eq_zero.2 fun a => ?_
      rw [seqSmp_apply hc j h.le, ite_eq_right, mul_zero]
      intro h'
      apply hz
      intro i hi
      have hij : i ≠ jj := fun e => by rw [e] at hi; simp [jj] at hi
      have := h' i (by omega)
      rwa [Function.update_of_ne hij] at this

/-- The product formula for the full run. -/
lemma seqSmp_apply_full (hc : DepAbove cen) (z : Fin n → ℤ) :
    seqSmp sd cen n 0 z = ∏ i, gaussZ (sd i) (cen z i) (z i) := by
  rw [seqSmp_apply sd cen hc n le_rfl, ite_eq_left fun i hi => absurd i.isLt (by omega)]
  congr 1
  ext i
  simp

end Seq

/-! ### Lemma 17 -/

section Lemma17

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- Independent sampling `z_j b̃_j ← D_{ℤ b̃_j, s, t_j b̃_j}` of each coordinate, i.e.
`z_j ← D_{ℤ, s_j, t_j}` with `s_j = s/‖b̃_j‖₂`. -/
def isoSmp (Bt : Matrix ι (Fin n) ℝ) (s : ℝ) (t : Fin n → ℝ) : PMF (Fin n → ℤ) :=
  seqSmp (fun j => sj (s := s) (colSq Bt) j) (fun _ => t) n 0

/-- **Lemma 17 (isotropic Gaussian in an orthogonal basis).** For orthogonal `B̃`, the coordinates
sampled independently from `D_{ℤ b̃_j, s, t_j b̃_j}` give `B̃z ← D_{Λ(B̃), s, B̃t}`:
`Pr[Z = z] = ρ_s(B̃(z - t)) / Σ_w ρ_s(B̃(w - t))`. -/
theorem lemma17 {s : ℝ} (hs : 0 < s) {Bt : Matrix ι (Fin n) ℝ} (hO : OrthCols Bt)
    (hpos : ∀ j, 0 < colSq Bt j) (t : Fin n → ℝ) (z : Fin n → ℤ) :
    (isoSmp Bt s t z).toReal = rhoR s (Bt *ᵥ fun j => (z j : ℝ) - t j) /
      ∑' w : Fin n → ℤ, rhoR s (Bt *ᵥ fun j => (w j : ℝ) - t j) := by
  have hsj := sj_pos hs (colSq Bt) hpos
  -- `Pr[Z = z] = ∏_j ρ_{s_j,t_j}(z_j)/ρ_{s_j,t_j}(ℤ) = ρ_s(B̃(z - t)) / P`
  have hval : ∀ w : Fin n → ℤ, (isoSmp Bt s t w).toReal =
      rhoR s (Bt *ᵥ fun j => (w j : ℝ) - t j) / ∏ j, rhoZ (sj (s := s) (colSq Bt) j) (t j) := by
    intro w
    rw [isoSmp, seqSmp_apply_full _ _ (fun _ _ _ _ => rfl), ENNReal.toReal_prod]
    simp only [gaussZ_toReal (hsj _)]
    rw [Finset.prod_div_distrib, rhoR_mulVec_orth hs hO hpos]
  -- by normalisation, `P = Σ_w ρ_s(B̃(w - t))`
  have hP : 0 < ∏ j, rhoZ (sj (s := s) (colSq Bt) j) (t j) :=
    Finset.prod_pos fun j _ => rhoZ_pos (hsj j) _
  have hsum : HasSum (fun w : Fin n → ℤ => rhoR s (Bt *ᵥ fun j => (w j : ℝ) - t j))
      (∏ j, rhoZ (sj (s := s) (colSq Bt) j) (t j)) := by
    have := (pmf_hasSum_toReal (isoSmp Bt s t)).mul_left
      (∏ j, rhoZ (sj (s := s) (colSq Bt) j) (t j))
    rw [mul_one] at this
    refine this.congr_fun fun w => ?_
    rw [hval, mul_div_cancel₀ _ hP.ne']
  rw [hval, hsum.tsum_eq]

end Lemma17

/-! ### Algorithm 1 and Lemmas 18, 19 -/

section Klein

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- `t'_j = t_j + Σ_{i>j} L_{ji}(t_i - z_i)` (Algorithm 1, line 2). -/
def tPrime (L : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) (z : Fin n → ℤ) (j : Fin n) : ℝ :=
  t j + ∑ i, if j < i then L j i * (t i - z i) else 0

/-- **Algorithm 1, `Klein_{B,s}(t)`.** Given the Gram–Schmidt decomposition `B = B̃ L` and
`s_j = s/‖b̃_j‖₂`: for `j = n, …, 1`, `t'_j ← t_j + Σ_{i>j} L_{ji}(t_i - z_i)` and
`z_j ← D_{ℤ, s_j, t'_j}`; return `z`. -/
def klein (Bt : Matrix ι (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (t : Fin n → ℝ) :
    PMF (Fin n → ℤ) :=
  seqSmp (fun j => sj (s := s) (colSq Bt) j) (tPrime L t) n 0

lemma tPrime_depAbove (L : Matrix (Fin n) (Fin n) ℝ) (t : Fin n → ℝ) : DepAbove (tPrime L t) := by
  intro z z' j h
  unfold tPrime
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hji
  · rw [h i hji]
  · rfl

/-- **Lemma 19, product form.** `Klein(z) = ∏_j D_{ℤ, s_j, t'_j}(z_j)`. -/
theorem klein_apply (Bt : Matrix ι (Fin n) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (t : Fin n → ℝ) (z : Fin n → ℤ) :
    klein Bt L s t z = ∏ j, gaussZ (sj (s := s) (colSq Bt) j) (tPrime L t z j) (z j) :=
  seqSmp_apply_full _ _ (tPrime_depAbove L t) z

omit [Fintype ι] in
/-- **Lemma 18.** `B(z - t) = B̃(z - t')`. -/
theorem lemma18 {B Bt : Matrix ι (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ} (hBL : B = Bt * L)
    (hL : UnitUpper L) (t : Fin n → ℝ) (z : Fin n → ℤ) :
    B *ᵥ (fun j => (z j : ℝ) - t j) = Bt *ᵥ fun j => (z j : ℝ) - tPrime L t z j := by
  -- the coordinates of `B(z - t)` in the basis `B̃` are `L(z - t) = z - t'`
  have hLz : L *ᵥ (fun j => (z j : ℝ) - t j) = fun j => (z j : ℝ) - tPrime L t z j := by
    funext i
    have hsplit : ∀ j, L i j * ((z j : ℝ) - t j) = (if i = j then (z i : ℝ) - t i else 0) -
        (if i < j then L i j * (t j - z j) else 0) := by
      intro j
      by_cases hji : i = j
      · subst hji; simp [hL.1]
      · rcases lt_or_gt_of_ne hji with h | h
        · rw [ite_eq_right hji, ite_eq_left h]; ring
        · rw [hL.2 i j h, ite_eq_right hji, ite_eq_right (lt_asymm h)]; ring
    simp only [Matrix.mulVec, dotProduct, tPrime]
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [hBL, ← Matrix.mulVec_mulVec, hLz]

/-- **Lemma 19.** `Klein(z) = ρ_s(B(t - z)) / ∏_j ρ_{s_j, t'_j}(ℤ)`, where the `t'_j` are those of
the run that outputs `z`. -/
theorem lemma19 {s : ℝ} (hs : 0 < s) {B Bt : Matrix ι (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B = Bt * L) (hL : UnitUpper L) (hO : OrthCols Bt) (hpos : ∀ j, 0 < colSq Bt j)
    (t : Fin n → ℝ) (z : Fin n → ℤ) :
    (klein Bt L s t z).toReal = rhoR s (B *ᵥ fun j => t j - z j) /
      ∏ j, rhoZ (sj (s := s) (colSq Bt) j) (tPrime L t z j) := by
  have hsj := sj_pos hs (colSq Bt) hpos
  rw [klein_apply, ENNReal.toReal_prod]
  simp only [gaussZ_toReal (hsj _)]
  rw [Finset.prod_div_distrib, rhoR_mulVec_orth hs hO hpos, ← lemma18 hBL hL]
  congr 1
  rw [← rhoR_neg, ← Matrix.mulVec_neg]
  congr 2
  funext j
  simp

end Klein

/-! ### The sandwich argument (proofs of Lemmas 7 and 20) -/

section Sandwich

variable {X : Type}

open Classical in
/-- The normalised weight `D(x) = w(x) / Σ_y w(y)` (a point mass if `Σ w` is `0` or `∞`). For
`w(z) = ρ_s(B(t - z))` this is the lattice Gaussian `D_{Λ(B), s, Bt}` on coefficient vectors. -/
def latGauss [Nonempty X] (w : X → ℝ) : PMF X :=
  if h : (∑' x, ENNReal.ofReal (w x)) ≠ 0 ∧ (∑' x, ENNReal.ofReal (w x)) ≠ ⊤ then
    PMF.normalize (fun x => ENNReal.ofReal (w x)) h.1 h.2
  else PMF.pure (Classical.arbitrary X)

lemma latGauss_toReal [Nonempty X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hS : Summable w)
    (hW : 0 < ∑' x, w x) (x : X) : (latGauss w x).toReal = w x / ∑' y, w y := by
  have hT : ∑' x, ENNReal.ofReal (w x) = ENNReal.ofReal (∑' x, w x) :=
    (ENNReal.ofReal_tsum_of_nonneg hw hS).symm
  have h : (∑' x, ENNReal.ofReal (w x)) ≠ 0 ∧ (∑' x, ENNReal.ofReal (w x)) ≠ ⊤ := by
    rw [hT]; exact ⟨(ENNReal.ofReal_pos.2 hW).ne', ENNReal.ofReal_ne_top⟩
  rw [latGauss, dite_eq_left h, PMF.normalize_apply, hT, ← ENNReal.ofReal_inv_of_pos hW,
    ← ENNReal.ofReal_mul (hw x), ENNReal.toReal_ofReal (mul_nonneg (hw x) (inv_nonneg.2 hW.le)),
    div_eq_mul_inv]

/-- `A · w t z ≤ S t z ≤ A · M · w t z` for all targets `t` and outputs `z`. -/
def Sandwiched {T Z : Type} (S : T → PMF Z) (w : T → Z → ℝ) (A M : ℝ) : Prop :=
  (∀ t z, 0 ≤ w t z) ∧ 0 < A ∧ 1 ≤ M ∧
    ∀ t z, A * w t z ≤ (S t z).toReal ∧ (S t z).toReal ≤ A * M * w t z

variable (K : PMF X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) {A M : ℝ} (hA : 0 < A)
  (hM : 1 ≤ M) (hlo : ∀ x, A * w x ≤ (K x).toReal) (hhi : ∀ x, (K x).toReal ≤ A * M * w x)

include hw hA hlo in
lemma summable_of_sandwich : Summable w :=
  ((pmf_summable_toReal K).div_const A).of_nonneg_of_le hw fun x => by
    rw [le_div_iff₀ hA, mul_comm]; exact hlo x

include hw hA hM hlo hhi in
/-- **Sandwich lemma.** If `A·w ≤ K ≤ A·M·w` pointwise for a `PMF` `K`, then
`|K(x) - D(x)| ≤ (M - 1) D(x)` for the normalised `D = w / Σ w`: both `K` and `D` sum to one. -/
theorem relErr_of_sandwich [Nonempty X] (x : X) :
    |(K x).toReal - (latGauss w x).toReal| ≤ (M - 1) * (latGauss w x).toReal := by
  have hS := summable_of_sandwich K w hw hA hlo
  set W := ∑' x, w x
  -- `A W ≤ 1 ≤ A M W`
  have hK1 : ∑' y, (K y).toReal = 1 := pmf_tsum_toReal K
  have hAW : A * W ≤ 1 := by
    rw [← hK1, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hlo (hS.mul_left A) (pmf_summable_toReal K)
  have hAMW : 1 ≤ A * M * W := by
    rw [← hK1, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hhi (pmf_summable_toReal K) (hS.mul_left _)
  have hM0 : 0 < M := by linarith
  have hW : 0 < W := by
    by_contra h
    have : A * M * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  rw [latGauss_toReal hw hS hW]
  have hwx := hw x
  have hupper : (K x).toReal ≤ M * (w x / W) := by
    calc (K x).toReal ≤ A * M * w x := hhi x
      _ ≤ M * (w x / W) := by
        rw [mul_div_assoc', le_div_iff₀ hW]
        nlinarith [mul_le_mul_of_nonneg_right hAW (show 0 ≤ M * w x by positivity)]
  have hlower : w x / W / M ≤ (K x).toReal := by
    calc w x / W / M ≤ A * w x := by
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_right hAMW hwx]
      _ ≤ (K x).toReal := hlo x
  have hDx : 0 ≤ w x / W := div_nonneg hwx hW.le
  rw [abs_le]
  constructor
  · -- `D - K ≤ (1 - 1/M) D ≤ (M - 1) D`
    have h1 : w x / W - (K x).toReal ≤ (1 - 1 / M) * (w x / W) := by
      have : w x / W / M = 1 / M * (w x / W) := by ring
      linarith
    have h2 : (1 - 1 / M) ≤ M - 1 := by
      have h3 : 2 - M ≤ 1 / M := by
        rw [← sub_nonneg]
        have : 1 / M - (2 - M) = (M - 1) ^ 2 / M := by field_simp; ring
        rw [this]; positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hDx]
  · linarith

end Sandwich

/-- The relative error of a sandwiched sampler with respect to its normalised weight. -/
theorem relErr_of_sandwiched {T Z : Type} [Nonempty Z] {S : T → PMF Z} {w : T → Z → ℝ} {A M : ℝ}
    (h : Sandwiched S w A M) (t : T) : PRelErrLe (S t) (latGauss (w t)) (M - 1) := fun z =>
  relErr_of_sandwich (S t) (w t) (h.1 t) h.2.1 h.2.2.1 (fun z => (h.2.2.2 t z).1)
    (fun z => (h.2.2.2 t z).2) z

/-- The two-sided bound used for the samplers: if `w / D` is a probability with
`θ D₀ ≤ D ≤ D₀`, then `w / D₀ ≤ w / D ≤ θ⁻¹ w / D₀`. -/
lemma div_sandwich {w D D₀ θ : ℝ} (hw : 0 ≤ w) (hD₀ : 0 < D₀) (hθ : 0 < θ) (hlo : θ * D₀ ≤ D)
    (hhi : D ≤ D₀) : 1 / D₀ * w ≤ w / D ∧ w / D ≤ 1 / D₀ * θ⁻¹ * w := by
  have hD : 0 < D := lt_of_lt_of_le (mul_pos hθ hD₀) hlo
  constructor
  · rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left hw hD hhi
  · calc w / D ≤ w / (θ * D₀) := div_le_div_of_nonneg_left hw (mul_pos hθ hD₀) hlo
      _ = 1 / D₀ * θ⁻¹ * w := by field_simp

/-- Proof of Lemma 20, last step: `((1+ε/N)/(1-ε/N))^N - 1 ≤ 2ε/(1-ε)` for `N ≥ 2`. The map
`N ↦ N ln((1+ε/N)/(1-ε/N))` is decreasing (its power series in `ε/N` has nonnegative
coefficients), so the bound is at most its value at `N = 2`, which is
`2ε/(1-ε/2)² ≤ 2ε/(1-ε)`. -/
lemma relErr_pow_le {ε : ℝ} {N : ℕ} (hN : 2 ≤ N) (hε : 0 < ε) (hε1 : ε < 1) :
    ((1 + ε / N) / (1 - ε / N)) ^ N - 1 ≤ 2 * ε / (1 - ε) := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set t := ε / N
  set u := ε / 2
  have ht0 : 0 < t := div_pos hε hN0
  have htu : t ≤ u := div_le_div_of_nonneg_left hε.le two_pos hN2
  have hu1 : u < 1 := by simp only [u]; linarith
  have ht1 : t < 1 := htu.trans_lt hu1
  have hu0 : 0 < u := ht0.trans_le htu
  -- `t ↦ (log(1+t) - log(1-t))/t` is increasing: compare the series termwise
  have hser : u * (log (1 + t) - log (1 - t)) ≤ t * (log (1 + u) - log (1 - u)) := by
    have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one (x := t)
      (by rw [abs_of_pos ht0]; exact ht1)).mul_left u
    have h2 := (Real.hasSum_log_sub_log_of_abs_lt_one (x := u)
      (by rw [abs_of_pos hu0]; exact hu1)).mul_left t
    refine hasSum_le (fun k => ?_) h1 h2
    have hk : t ^ (2 * k) ≤ u ^ (2 * k) := pow_le_pow_left₀ ht0.le htu _
    have hc : 0 ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * (u * t) := by positivity
    calc u * (2 * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1))
        = 2 * (1 / (2 * (k : ℝ) + 1)) * (u * t) * t ^ (2 * k) := by ring
      _ ≤ 2 * (1 / (2 * (k : ℝ) + 1)) * (u * t) * u ^ (2 * k) :=
          mul_le_mul_of_nonneg_left hk hc
      _ = t * (2 * (1 / (2 * (k : ℝ) + 1)) * u ^ (2 * k + 1)) := by ring
  -- hence `N log((1+t)/(1-t)) ≤ 2 log((1+u)/(1-u))`
  have hlog : log (((1 + t) / (1 - t)) ^ N) ≤ log (((1 + u) / (1 - u)) ^ 2) := by
    rw [log_pow, log_pow, log_div (by linarith) (by linarith), log_div (by linarith) (by linarith)]
    have e : (N : ℝ) * t = 2 * u := by simp only [t, u]; field_simp
    -- multiply `hser` by `N / u`
    have := mul_le_mul_of_nonneg_left hser (by positivity : (0 : ℝ) ≤ N / u)
    calc (N : ℝ) * (log (1 + t) - log (1 - t))
        = N / u * (u * (log (1 + t) - log (1 - t))) := by field_simp
      _ ≤ N / u * (t * (log (1 + u) - log (1 - u))) := this
      _ = (2 : ℕ) * (log (1 + u) - log (1 - u)) := by
          rw [← mul_assoc, div_mul_eq_mul_div, e]; push_cast; field_simp
  have hpow : ((1 + t) / (1 - t)) ^ N ≤ ((1 + u) / (1 - u)) ^ 2 :=
    (log_le_log_iff (pow_pos (div_pos (by linarith) (by linarith)) _)
      (pow_pos (div_pos (by linarith) (by linarith)) _)).1 hlog
  -- the value at `N = 2` is `2ε/(1-ε/2)² ≤ 2ε/(1-ε)`
  have h2 : ((1 + u) / (1 - u)) ^ 2 - 1 ≤ 2 * ε / (1 - ε) := by
    have h1u : 0 < 1 - u := by linarith
    have h1e : 0 < 1 - ε := by linarith
    rw [div_pow, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) h1e]
    simp only [u]
    nlinarith [sq_nonneg ε, mul_pos hε hε]
  linarith

lemma eps_div_lt_one {ε : ℝ} {n : ℕ} (hε1 : ε < 1 / 4) (hn : 2 ≤ n) : ε / n < 1 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_one (by linarith)]; linarith

/-- `((1-e)/(1+e))^N)⁻¹ = ((1+e)/(1-e))^N`. -/
lemma inv_pow_ratio (e : ℝ) (N : ℕ) : (((1 - e) / (1 + e)) ^ N)⁻¹ = ((1 + e) / (1 - e)) ^ N := by
  rw [← inv_pow, inv_div]

/-- `1 ≤ ((1+e)/(1-e))^N` for `0 ≤ e < 1`. -/
lemma one_le_pow_ratio {e : ℝ} (he : 0 ≤ e) (he1 : e < 1) (N : ℕ) :
    1 ≤ ((1 + e) / (1 - e)) ^ N :=
  one_le_pow₀ (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- The last step of the proofs of Corollary 1 and Lemma 20: `δ_RE(P, Q) ≤ 2ε/(1-ε)` and Lemma 6
give `R_a(P ‖ Q) ≤ 1 + a(2ε/(1-ε))²/2 = 1 + 2aε²/(1-ε)²` for `a ≥ 2`. -/
lemma prenyi_le_of_relErr {Z : Type} {P Q : PMF Z} {ε a : ℝ}
    (h : PRelErrLe P Q (2 * ε / (1 - ε))) (hε : 0 < ε) (hε1 : ε < 1 / 4) (ha : 2 ≤ a) :
    prenyi a P Q ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  have ha1 : 0 < a - 1 := by linarith
  have hT : 0 ≤ 1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by positivity
  have hr := lemma6_rsum P Q h (div_pos (by linarith) (by linarith)) ha
  have e : 1 + a * (2 * ε / (1 - ε)) ^ 2 / 2 = 1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by
    rw [div_pow]; ring
  rw [e] at hr
  calc prenyi a P Q = rsum a P Q ^ (1 / (a - 1)) := rfl
    _ ≤ ENNReal.ofReal ((1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) ^ (a - 1)) ^ (1 / (a - 1)) :=
        ENNReal.rpow_le_rpow hr (by positivity)
    _ = ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg hT _) (by positivity), ← rpow_mul hT,
          mul_one_div_cancel ha1.ne', rpow_one]

/-- Lemma 6 applied with a bound `δ_RE(P, Q) ≤ δ`, as in the proofs of Lemma 8 and Corollary 1:
for `sup(P) = sup(Q)` and `a ≥ 2`, `R_a(P ‖ Q) ≤ 1 + aδ²/2`. Lemma 6 needs `δ_RE(P, Q) > 0`; if
`δ_RE(P, Q) = 0`, then `P = Q` and `R_a(P ‖ Q) = 1`. -/
lemma prenyi_le_of_pRelErr_le {Z : Type*} {P Q : PMF Z} (hsup : P.support = Q.support) {δ a : ℝ}
    (hδ0 : 0 ≤ δ) (h : pRelErr P Q ≤ ENNReal.ofReal δ) (ha : 2 ≤ a) :
    prenyi a P Q ≤ ENNReal.ofReal (1 + a * δ ^ 2 / 2) := by
  have hδ : pRelErr P Q = ENNReal.ofReal (pRelErr P Q).toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).symm
  have hδδ : (pRelErr P Q).toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ0 h
  rcases (ENNReal.toReal_nonneg (a := pRelErr P Q)).eq_or_lt with h0 | hpos
  · -- `δ_RE(P, Q) = 0`: `P = Q` and `R_a(P ‖ P) = 1`
    rw [eq_of_pRelErr_eq_zero hsup (by rw [hδ, ← h0, ENNReal.ofReal_zero]), prenyi,
      rsum_same (by linarith), ENNReal.one_rpow, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
  · refine (lemma6 P Q hsup hδ hpos ha).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

/-! ### Lemma 20 -/

section Lemma20

variable {ι : Type} [Fintype ι] {n : ℕ}

/-- In the proof of Lemma 20: `s_j ≥ s/‖B‖_GS ≥ η_ε(ℤ^N) ≥ η_{ε/N}(ℤ)` (`lemma20_hη`), so
[MR04, Lemma 4.4] (`mr04_lemma44`) gives
`ρ_{s_j, c}(ℤ) ∈ [(1-ε/N)/(1+ε/N), 1] · ρ_{s_j}(ℤ)`. -/
lemma klein_smoothing {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    {Bt : Matrix ι (Fin n) ℝ} (hpos : ∀ j, 0 < colSq Bt j)
    (hsη : smoothingZn (Fin N) ε * gsNorm Bt ≤ s) (j : Fin n) (c : ℝ) :
    (1 - ε / N) / (1 + ε / N) * rhoZ (sj (s := s) (colSq Bt) j) 0 ≤
        rhoZ (sj (s := s) (colSq Bt) j) c ∧
      rhoZ (sj (s := s) (colSq Bt) j) c ≤ rhoZ (sj (s := s) (colSq Bt) j) 0 := by
  have hsj := sj_pos hs (colSq Bt) hpos j
  have hb := Real.sqrt_pos.2 (hpos j)
  have h1 : smoothingZn (Fin N) ε ≤ sj (s := s) (colSq Bt) j := by
    rw [sj, le_div_iff₀ hb]
    exact (mul_le_mul_of_nonneg_left (sqrt_colSq_le_gsNorm Bt j)
      (smoothingZn_nonneg ε)).trans hsη
  exact mr04_lemma44 hsj (div_pos hε (by exact_mod_cast hN))
    (lemma20_hη hN hε _ hsj h1) c

/-- The Klein sampler is sandwiched by `ρ_s(B(t - z))` with `A = 1/∏_j ρ_{s_j}(ℤ)` and
`M = ((1+e)/(1-e))^n`, if every `ρ_{s_j, c}(ℤ)` lies in `[(1-e)/(1+e), 1] · ρ_{s_j}(ℤ)`. -/
theorem klein_sandwiched {s e : ℝ} (hs : 0 < s) (he : 0 ≤ e) (he1 : e < 1)
    {B Bt : Matrix ι (Fin n) ℝ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hBL : B = Bt * L) (hL : UnitUpper L) (hO : OrthCols Bt) (hpos : ∀ j, 0 < colSq Bt j)
    (hsm : ∀ j c, (1 - e) / (1 + e) * rhoZ (sj (s := s) (colSq Bt) j) 0 ≤
        rhoZ (sj (s := s) (colSq Bt) j) c ∧
      rhoZ (sj (s := s) (colSq Bt) j) c ≤ rhoZ (sj (s := s) (colSq Bt) j) 0) :
    Sandwiched (klein Bt L s) (fun t z => rhoR s (B *ᵥ fun j => t j - z j))
      (1 / ∏ j, rhoZ (sj (s := s) (colSq Bt) j) 0) (((1 + e) / (1 - e)) ^ n) := by
  have hsj := sj_pos hs (colSq Bt) hpos
  have hθ : 0 < (1 - e) / (1 + e) := div_pos (by linarith) (by linarith)
  have hP0 : 0 < ∏ j, rhoZ (sj (s := s) (colSq Bt) j) 0 :=
    Finset.prod_pos fun j _ => rhoZ_pos (hsj j) 0
  refine ⟨fun t z => (rhoR_pos _ _).le, one_div_pos.2 hP0, one_le_pow_ratio he he1 n,
    fun t z => ?_⟩
  rw [lemma19 hs hBL hL hO hpos, ← inv_pow_ratio]
  refine div_sandwich (rhoR_pos _ _).le hP0 (pow_pos hθ n) ?_
    (Finset.prod_le_prod₀ (fun j _ => (rhoZ_pos (hsj j) _).le) fun j _ => (hsm j _).2)
  have hc : ((1 - e) / (1 + e)) ^ n * ∏ j, rhoZ (sj (s := s) (colSq Bt) j) 0 =
      ∏ j, ((1 - e) / (1 + e) * rhoZ (sj (s := s) (colSq Bt) j) 0) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hc]
  exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg hθ.le (rhoZ_pos (hsj j) 0).le)
    fun j _ => (hsm j _).1

/-- **Proof of Lemma 20, relative error.** For `B ∈ ℝ^{ι × 2n}` with Gram–Schmidt decomposition
`B = B̃ L`, `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS` and `ε ∈ (0, 1/4)`,
`δ_RE(Klein(t), D_{Λ(B), s, Bt}) ≤ ((1+ε/2n)/(1-ε/2n))^{2n} - 1 ≤ 2ε/(1-ε)`. -/
theorem klein_relErr {B Bt : Matrix ι (Fin (2 * n)) ℝ} {L : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hn : 0 < n) (hBL : B = Bt * L) (hL : UnitUpper L) (hO : OrthCols Bt)
    (hpos : ∀ j, 0 < colSq Bt j) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hsη : smoothingZn (Fin (2 * n)) ε * gsNorm Bt ≤ s) (t : Fin (2 * n) → ℝ) :
    PRelErrLe (klein Bt L s t) (latGauss fun z => rhoR s (B *ᵥ fun j => t j - z j))
        (((1 + ε / ↑(2 * n)) / (1 - ε / ↑(2 * n))) ^ (2 * n) - 1) ∧
      ((1 + ε / ↑(2 * n)) / (1 - ε / ↑(2 * n))) ^ (2 * n) - 1 ≤ 2 * ε / (1 - ε) :=
  ⟨relErr_of_sandwiched (klein_sandwiched hs (div_nonneg hε.le (Nat.cast_nonneg _))
      (eps_div_lt_one hε1 (by omega)) hBL hL hO hpos
      (klein_smoothing hs hε (by omega) hpos hsη)) t,
    relErr_pow_le (by omega) hε (by linarith)⟩

/-- **Lemma 20 (Rényi divergence of the Klein sampler, [Pre17, Lem. 6]).** Let `n > 0`, `a ≥ 2`,
`ε ∈ (0, 1/4)`, `B ∈ ℝ^{ι × 2n}` with Gram–Schmidt decomposition `B = B̃ L`, and
`s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS`. Then for every target `t` (for instance `t = B⁻¹ (c, 0)`),
`R_a(Klein(t) ‖ D_{Λ(B), s, Bt}) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem lemma20 {B Bt : Matrix ι (Fin (2 * n)) ℝ} {L : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hn : 0 < n) (hBL : B = Bt * L) (hL : UnitUpper L) (hO : OrthCols Bt)
    (hpos : ∀ j, 0 < colSq Bt j) {s ε a : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (ha : 2 ≤ a) (hsη : smoothingZn (Fin (2 * n)) ε * gsNorm Bt ≤ s) (t : Fin (2 * n) → ℝ) :
    prenyi a (klein Bt L s t) (latGauss fun z => rhoR s (B *ᵥ fun j => t j - z j)) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  obtain ⟨h1, h2⟩ := klein_relErr hn hBL hL hO hpos hs hε hε1 hsη t
  exact prenyi_le_of_relErr (fun z => (h1 z).trans (mul_le_mul_of_nonneg_right h2
    ENNReal.toReal_nonneg)) hε hε1 ha

end Lemma20

end Falcon
