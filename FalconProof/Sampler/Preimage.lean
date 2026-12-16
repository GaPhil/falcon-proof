import FalconProof.Sampler.FFO
import FalconProof.Sampler.Coeff
import FalconProof.Cited.MR04

/-!
# The FFO sampler as a preimage sampler on `ℤ^{2n}`: Lemma 7 and Corollary 1

For an NTRU-type basis `B ∈ R(k)^{2×2}` (columns `b₀, b₁`, `n = 2^k`) and a syndrome `c ∈ R(k)`,
`PreSmp(B, s, (c, 0))` samples `z ← ffSampling(t, T_B)` with `t = B⁻¹(c, 0)` and outputs
`(c, 0) - Bz = B(t - z)`, written as `2n` integer coefficients (`ffoPreSmp`).

* `preTarget B c = B⁻¹ (c, 0)` (Cramer's rule, for `det B` a unit of `Q(k)`); `bmul_preTarget`.
* `preimVec B c z ∈ ℤ^{Fin n ⊕ Fin n}`: the coefficients of `(c, 0) - Bz`.
* `rho_preimVec`: `ρ_s(preimVec B c z) = ρ_s(B(t - z))`.
* `preimVec_injective`: `z ↦ preimVec B c z` is injective.
* `latB B = Λ(B) = {Bz : z ∈ R(k)²}` and `synVec c = (c, 0)` in coefficients;
  `discGaussCoset (2^k) s (latB B) (synVec c)` is `D_{Λ(B)_{(c,0)}, s}`, the discrete Gaussian
  `ρ_s(v)/ρ_s(Λ(B) + (c, 0))` on the coset `Λ(B) + (c, 0)` (Definition 6, `discGaussCoset`).
  `mem_cosetB_iff`: `v ∈ Λ(B) + (c, 0)` iff `v = preimVec B c z` for some `z`.
* `lemma7` (**Lemma 7**): for `ε ∈ (0, 1/4)` and `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS`,
  `δ_RE(PreSmp(B, s, (c, 0)), D_{Λ(B)_{(c,0)}, s}) ≤ ((1+ε/2n)/(1-ε/2n))^{2n} - 1 ≤ 2ε/(1-ε)`.
* `cor1` (**Corollary 1**): under the same hypotheses, for `a ≥ 2`,
  `R_a(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)}, s}) ≤ 1 + 2aε²/(1-ε)²`.

Here `η_ε(ℤ^{2n}) = smoothingZn (Fin (2n)) ε` and `‖B‖_GS = gsNormM B`, the Gram–Schmidt norm of
the columns of `M_{2^k/1}(B)`. The proofs use [MR04, Lemma 4.4] (`mr04_lemma44`) and
`η_{ε/2n}(ℤ) ≤ η_ε(ℤ^{2n})` (`lemma20_hη`).
-/

open Real Finset

noncomputable section

namespace Falcon

variable {k : ℕ}

/-- A basis `B ∈ R(k)^{2×2}`: the columns `b₀ = B.1` and `b₁ = B.2`. -/
abbrev IntBasis (k : ℕ) : Type := (Fin 2 → Rd k) × (Fin 2 → Rd k)

/-- `B` in `Q(k)^{2×2}`. -/
def castB (B : IntBasis k) : (Fin 2 → Qd k) × (Fin 2 → Qd k) :=
  (fun r => Rd.cast k (B.1 r), fun r => Rd.cast k (B.2 r))

/-- `det B = b₀,₀ b₁,₁ - b₁,₀ b₀,₁`. -/
def detB (B : IntBasis k) : Rd k := B.1 0 * B.2 1 - B.2 0 * B.1 1

/-- `t = B⁻¹ (c, 0) = det(B)⁻¹ (c b₁,₁, -c b₀,₁)`. -/
def preTarget (B : IntBasis k) (c : Rd k) : Qd k × Qd k :=
  (Rd.cast k c * Rd.cast k (B.2 1) * Ring.inverse (Rd.cast k (detB B)),
    -(Rd.cast k c * Rd.cast k (B.1 1)) * Ring.inverse (Rd.cast k (detB B)))

/-- `B t = (c, 0)` for `t = preTarget B c`. -/
theorem bmul_preTarget (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) (c : Rd k) :
    bmul (castB B) (preTarget B c) = ![Rd.cast k c, 0] := by
  have h := Ring.inverse_mul_cancel _ hdet
  simp only [detB, map_sub, map_mul] at h
  funext r
  fin_cases r
  · simp only [bmul, preTarget, castB, detB, map_sub, map_mul, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]
    linear_combination (Rd.cast k c) * h
  · simp only [bmul, preTarget, castB, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

/-- The integer vector `(c, 0) - Bz ∈ ℤ^{Fin n ⊕ Fin n}` (coefficients of both rows). -/
def preimVec (B : IntBasis k) (c : Rd k) (z : Rd k × Rd k) : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ :=
  Sum.elim (Rd.coefZ k (c - (z.1 * B.1 0 + z.2 * B.2 0)))
    (Rd.coefZ k (-(z.1 * B.1 1 + z.2 * B.2 1)))

/-- `B(t - z) = (c, 0) - Bz` in `Q(k)²`. -/
lemma bmul_preTarget_sub (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) (c : Rd k)
    (z : Rd k × Rd k) :
    bmul (castB B) (preTarget B c - Rd.castP k z) =
      ![Rd.cast k (c - (z.1 * B.1 0 + z.2 * B.2 0)), Rd.cast k (-(z.1 * B.1 1 + z.2 * B.2 1))] := by
  have h := congrFun (bmul_preTarget B hdet c)
  funext r
  have hr := h r
  fin_cases r
  · simp only [bmul, castB, Rd.castP, Prod.fst_sub, Prod.snd_sub, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, map_sub, map_add, map_mul] at hr ⊢
    linear_combination hr
  · simp only [bmul, castB, Rd.castP, Prod.fst_sub, Prod.snd_sub, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero, map_neg, map_add, map_mul] at hr ⊢
    linear_combination hr

/-- **`ρ_s((c, 0) - Bz) = ρ_s(B(t - z))`** for `t = B⁻¹(c, 0)`, with the ℓ₂ norm of `ℤ^{2n}` on the
left (`rho`) and the coefficient ℓ₂ norm on `Q(k)²` on the right. -/
theorem rho_preimVec (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) (c : Rd k) (s : ℝ)
    (z : Rd k × Rd k) :
    rho s (preimVec B c z) = rhoQ s (bmul (castB B) (preTarget B c - Rd.castP k z)) := by
  rw [rho, rhoQ, bmul_preTarget_sub B hdet, Qd.nrm_eq_coef, Fin.sum_univ_two,
    Fintype.sum_sum_type]
  simp only [preimVec, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Qd.coefR_cast]

/-- `z ↦ (c, 0) - Bz` is injective when `det B` is a unit of `Q(k)`. -/
theorem preimVec_injective (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) (c : Rd k) :
    Function.Injective (preimVec B c) := by
  intro z z' h
  have h0 := congrArg (fun v => Rd.coefZ k |>.symm fun i => v (Sum.inl i)) h
  have h1 := congrArg (fun v => Rd.coefZ k |>.symm fun i => v (Sum.inr i)) h
  simp only [preimVec, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply] at h0 h1
  have e0 := congrArg (Rd.cast k) h0
  have e1 := congrArg (Rd.cast k) h1
  simp only [map_sub, map_add, map_mul, map_neg] at e0 e1
  -- Cramer: `B w = 0` with `det B` a unit gives `w = 0`
  obtain ⟨u, hu⟩ := hdet.exists_left_inv
  simp only [detB, map_sub, map_mul] at hu
  have hinj : ∀ a b : Rd k, Rd.cast k a = Rd.cast k b → a = b := fun a b hab =>
    (Rd.coefZ k).injective (funext fun j => by
      have := congrArg (fun x => Qd.coefR k x j) hab
      simp only [Qd.coefR_cast] at this
      exact_mod_cast this)
  have w0 : Rd.cast k z.1 = Rd.cast k z'.1 := by
    linear_combination (-(u * Rd.cast k (B.2 1))) * e0 + (u * Rd.cast k (B.2 0)) * e1 +
      (Rd.cast k z'.1 - Rd.cast k z.1) * hu
  have w1 : Rd.cast k z.2 = Rd.cast k z'.2 := by
    linear_combination (u * Rd.cast k (B.1 1)) * e0 - (u * Rd.cast k (B.1 0)) * e1 +
      (Rd.cast k z'.2 - Rd.cast k z.2) * hu
  exact Prod.ext (hinj _ _ w0) (hinj _ _ w1)

lemma coefR_zero : ∀ (k : ℕ), Qd.coefR k 0 = 0
  | 0 => funext fun _ => rfl
  | k + 1 => funext fun j => by
    obtain ⟨⟨i, b⟩, rfl⟩ := (pe k).surjective j
    rw [Qd.coefR_succ]
    fin_cases b <;> simp [coefR_zero k]

/-- **`B†B` is positive definite** for `B ∈ R(k)^{2×2}` with `det B` a unit of `Q(k)` (for NTRU
bases `det B = ±q`). -/
theorem posDef_of_det (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) :
    PosDefB (castB B) := by
  intro x hx
  refine lt_of_le_of_ne (by rw [Qd.nrm_eq_coef]; positivity) fun h0 => hx ?_
  rw [Qd.nrm_eq_coef] at h0
  have hrow : ∀ r, bmul (castB B) x r = 0 := fun r => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by positivity)).1 h0.symm r
      (Finset.mem_univ r)
    have h2 : ∀ j, Qd.coefR k (bmul (castB B) x r) j = 0 := fun j =>
      pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 j (Finset.mem_univ j))
    exact (Qd.coefR k).injective (by rw [coefR_zero]; exact funext h2)
  have e0 := hrow 0
  have e1 := hrow 1
  simp only [bmul, castB] at e0 e1
  obtain ⟨u, hu⟩ := hdet.exists_left_inv
  simp only [detB, map_sub, map_mul] at hu
  refine Prod.ext ?_ ?_
  · change x.1 = 0
    linear_combination (u * Rd.cast k (B.2 1)) * e0 - (u * Rd.cast k (B.2 0)) * e1 - x.1 * hu
  · change x.2 = 0
    linear_combination (-(u * Rd.cast k (B.1 1))) * e0 + (u * Rd.cast k (B.1 0)) * e1 - x.2 * hu

/-! ### The coset `Λ(B) + (c, 0)` and the target of Lemma 7 -/

lemma Rd.coefZ_add (a b : Rd k) : Rd.coefZ k (a + b) = Rd.coefZ k a + Rd.coefZ k b := by
  have h : ∀ x : Rd k, Rd.coefZ k x = (coeffBasis (2 ^ k) ℤ).equivFun (Rd.toPoly k x) :=
    fun x => (towEquiv_coeff ZTower k x).symm
  rw [h, h, h, map_add, map_add]

/-- The coefficients of `Bz ∈ R(k)²`. -/
def latVec (B : IntBasis k) (z : Rd k × Rd k) : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ :=
  Sum.elim (Rd.coefZ k (z.1 * B.1 0 + z.2 * B.2 0)) (Rd.coefZ k (z.1 * B.1 1 + z.2 * B.2 1))

/-- The lattice `Λ(B) = {Bz : z ∈ R(k)²}` in `ℤ^{2n}`. -/
def latB (B : IntBasis k) : Set (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ) := Set.range (latVec B)

/-- The coefficients of `(c, 0) ∈ R(k)²`. -/
def synVec (c : Rd k) : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ := Sum.elim (Rd.coefZ k c) 0

open Classical in
/-- `D_{Λ+t,s}`: the discrete Gaussian on the coset `Λ + t` (Definition 6), `ρ_s(x)/ρ_s(Λ+t)`.
For `Λ = Λ(B)` (`latB B`) and `t = (c, 0)` (`synVec c`) it is `D_{Λ(B)_{(c,0)}, s}`. -/
def discGaussCoset (n : ℕ) (s : ℝ) (Λ : Set (Fin n ⊕ Fin n → ℤ)) (t : Fin n ⊕ Fin n → ℤ) :
    PMF (Fin n ⊕ Fin n → ℤ) :=
  latGauss fun x => if x - t ∈ Λ then rho s x else 0

/-- **`PreSmp(B, s, (c, 0))` of the FFO sampler**: `z ← ffSampling(B⁻¹(c, 0), T_B)`, output
`(c, 0) - Bz`. -/
def ffoPreSmp (B : IntBasis k) (s : ℝ) (c : Rd k) : PMF (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ) :=
  (ffSampling s k (ffLDL k (gram (castB B))) (preTarget B c)).map (preimVec B c)

/-- `v ∈ Λ(B) + (c, 0)` if and only if `v = (c, 0) - Bz` for some `z ∈ R(k)²`. -/
lemma mem_cosetB_iff (B : IntBasis k) (c : Rd k) (v : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ) :
    v - synVec c ∈ latB B ↔ ∃ z, preimVec B c z = v := by
  have e : ∀ z : Rd k × Rd k, preimVec B c z = synVec c + latVec B (-z) := fun z => by
    funext x
    rcases x with i | i
    · simp only [preimVec, synVec, latVec, Sum.elim_inl, Pi.add_apply, Prod.fst_neg,
        Prod.snd_neg]
      rw [← Pi.add_apply (Rd.coefZ k c), ← Rd.coefZ_add]
      ring_nf
    · simp only [preimVec, synVec, latVec, Sum.elim_inr, Pi.add_apply, Pi.zero_apply, zero_add,
        Prod.fst_neg, Prod.snd_neg]
      ring_nf
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨-z, ?_⟩
    rw [e, neg_neg, hz, add_sub_cancel]
  · rintro ⟨z, rfl⟩
    exact ⟨-z, by rw [e, add_sub_cancel_left]⟩

/-- **Proof of Lemma 7, relative error**: the sandwich of `ffSampling` (`ffo_sandwiched`, which uses
[MR04, Lemma 4.4] and `η_{ε/2n}(ℤ) ≤ η_ε(ℤ^{2n})`) carried to `ℤ^{2n}` by `z ↦ (c, 0) - Bz`, and the
step "both distributions sum to one" (`relErr_of_sandwiched`). -/
theorem ffo_relErr (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hsη : smoothingZn (Fin (2 * 2 ^ k)) ε * gsNormM (castB B) ≤ s) (c : Rd k) :
    PRelErrLe (ffoPreSmp B s c) (discGaussCoset (2 ^ k) s (latB B) (synVec c))
        (((1 + ε / ((2 * 2 ^ k : ℕ) : ℝ)) / (1 - ε / ((2 * 2 ^ k : ℕ) : ℝ))) ^ (2 * 2 ^ k) - 1) ∧
      ((1 + ε / ((2 * 2 ^ k : ℕ) : ℝ)) / (1 - ε / ((2 * 2 ^ k : ℕ) : ℝ))) ^ (2 * 2 ^ k) - 1 ≤
        2 * ε / (1 - ε) := by
  classical
  have hN : 2 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have hS := ((ffo_sandwiched hs hε hε1 k (castB B) (posDef_of_det B hdet) hsη).comp
    (preTarget B)).map (fun c => preimVec B c) (fun c => preimVec_injective B hdet c)
    (fun c v => if v - synVec c ∈ latB B then rho s v else 0)
    (fun c z => by
      rw [ite_eq_left ((mem_cosetB_iff B c _).2 ⟨z, rfl⟩), rho_preimVec B hdet])
    (fun c v hv => by
      rw [ite_eq_right fun h => (fun ⟨z, hz⟩ => hv z hz) ((mem_cosetB_iff B c v).1 h)])
  exact ⟨relErr_of_sandwiched hS c, relErr_pow_le hN hε (by linarith)⟩

/-- **Lemma 7 (relative error of the FFO sampler).** Let `n = 2^k`, `ε ∈ (0, 1/4)`,
`B ∈ R(k)^{2×2}` a basis (`det B` a unit of `Q(k)`), `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS` and `c` a
syndrome. Then for `Λ = Λ(B)_{(c,0)}`,
`δ_RE(PreSmp(B, s, (c, 0)), D_{Λ, s}) ≤ ((1+ε/2n)/(1-ε/2n))^{2n} - 1 ≤ 2ε/(1-ε)`.
Definition 9 defines `δ_RE(P, Q)` for `sup(P) = sup(Q)`; the first conjunct states this. -/
theorem lemma7 (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) (hε1 : ε < 1 / 4)
    (hsη : smoothingZn (Fin (2 * 2 ^ k)) ε * gsNormM (castB B) ≤ s) (c : Rd k) :
    (ffoPreSmp B s c).support = (discGaussCoset (2 ^ k) s (latB B) (synVec c)).support ∧
    pRelErr (ffoPreSmp B s c) (discGaussCoset (2 ^ k) s (latB B) (synVec c)) ≤ ENNReal.ofReal
        (((1 + ε / ((2 * 2 ^ k : ℕ) : ℝ)) / (1 - ε / ((2 * 2 ^ k : ℕ) : ℝ))) ^ (2 * 2 ^ k) - 1) ∧
      ((1 + ε / ((2 * 2 ^ k : ℕ) : ℝ)) / (1 - ε / ((2 * 2 ^ k : ℕ) : ℝ))) ^ (2 * 2 ^ k) - 1 ≤
        2 * ε / (1 - ε) :=
  have h := ffo_relErr B hdet hs hε hε1 hsη c
  ⟨support_eq_of_PRelErrLe h.1 (h.2.trans_lt (by
    rw [div_lt_one (by linarith)]; linarith)), pRelErr_le_of_PRelErrLe h.1, h.2⟩

/-- **Corollary 1 (Rényi divergence of the FFO sampler).** Let `n = 2^k`, `a ≥ 2`,
`ε ∈ (0, 1/4)`, `B ∈ R(k)^{2×2}` a basis (`det B` a unit of `Q(k)`), `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS`
and `c` a syndrome. Then for `Λ = Λ(B)_{(c,0)}`,
`R_a(PreSmp(B, s, (c, 0)) ‖ D_{Λ, s}) ≤ 1 + 2aε²/(1-ε)²` (Lemmas 6 and 7). -/
theorem cor1 (B : IntBasis k) (hdet : IsUnit (Rd.cast k (detB B))) {s ε a : ℝ} (hs : 0 < s)
    (hε : 0 < ε) (hε1 : ε < 1 / 4) (ha : 2 ≤ a)
    (hsη : smoothingZn (Fin (2 * 2 ^ k)) ε * gsNormM (castB B) ≤ s) (c : Rd k) :
    prenyi a (ffoPreSmp B s c) (discGaussCoset (2 ^ k) s (latB B) (synVec c)) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  obtain ⟨hsup, h1, h2⟩ := lemma7 B hdet hs hε hε1 hsη c
  have e : 1 + a * (2 * ε / (1 - ε)) ^ 2 / 2 = 1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by
    rw [div_pow]; ring
  rw [← e]
  exact prenyi_le_of_pRelErr_le hsup (div_nonneg (by linarith) (by linarith))
    (h1.trans (ENNReal.ofReal_le_ofReal h2)) ha

end Falcon
