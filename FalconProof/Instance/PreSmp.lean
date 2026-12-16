import FalconProof.Instance.Falcon
import FalconProof.Sampler.Preimage

/-!
# The FFO sampler as `PreSmp` of the instantiated scheme

For `n = 2^k`, the trapdoor `(f, g, F, G)` gives the basis `B_{f,g} = [[g, G], [-f, -F]]`, carried to
the FFT tower `R(k)` by `Rd.toPoly` (`truBasis`). `PreSmp(B, s, (c, 0))` samples
`z ← ffSampling(t, T_B)` with `t = B⁻¹(c̃, 0)` and outputs `(c̃, 0) − Bz` (`preSmpFFO`).

* `preimVec_eq_coeffV`: `(c̃, 0) − Bz` in coefficients is `coeffV((c̃, 0) − B_{f,g}·φ(z))` for the
  coefficient bijection `φ = Rd.toPoly`.
* `Lemma3GS`: the second half of Lemma 3, `‖B_{f,g}‖_GS ≤ α√q`.
* `cosetGauss_eq_dLat`: by Lemma 3, `D_{Λ(B)_{(c̃,0)},s}` (`discGaussCoset`) is `D_{Λ_c}` of the
  instance, so Lemma 7 and Corollary 1 for the FFO sampler (`ffo_relErr`, `cor1`) are about
  `PreSmp` and `D_{Λ_c}`.
* `gsNormM_le_of_lemma3GS`: Lemma 3's bound on the Gram–Schmidt norm of Definition 7 bounds the
  norm `gsNormM` of Lemma 7 (`gsNormM_eq_natCol`).

`‖B‖_GS` in Lemma 7 is the Gram–Schmidt norm of `M_{2^k/1}(B)` (`gsNormM`, `Sampler/GSNorm.lean`),
and `η_ε(ℤ^{2n}) = smoothingZn (Fin 2n) ε`.
-/

open scoped ENNReal
open Real Finset

noncomputable section

namespace Falcon

variable (k : ℕ) (q : ℕ) [NeZero q] [Fact (1 < q)]

/-- `B_{f,g}` with entries in the tower `R(k)`: columns `(g, -f)` and `(G, -F)`. -/
def truBasis (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) : IntBasis k :=
  (![(Rd.toPoly k).symm t.2.1, (Rd.toPoly k).symm (-t.1)],
    ![(Rd.toPoly k).symm t.2.2.2, (Rd.toPoly k).symm (-t.2.2.1)])

/-- The coefficient bijection `R(k)² → R²`. -/
def phiTow (z : Rd k × Rd k) : Fin 2 → Rz (2 ^ k) := ![Rd.toPoly k z.1, Rd.toPoly k z.2]

lemma phiTow_surjective : Function.Surjective (phiTow k) := fun w =>
  ⟨((Rd.toPoly k).symm (w 0), (Rd.toPoly k).symm (w 1)), by
    funext i; fin_cases i <;> simp [phiTow]⟩

lemma coeffZ_toPoly (x : Rd k) : coeffZ (2 ^ k) (Rd.toPoly k x) = Rd.coefZ k x :=
  towEquiv_coeff ZTower k x

/-- `(c̃, 0) − Bz` in coefficients is `coeffV((c̃, 0) − B_{f,g}·φ(z))`. -/
lemma preimVec_eq_coeffV (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) (c : Rz (2 ^ k))
    (z : Rd k × Rd k) :
    preimVec (truBasis k t) ((Rd.toPoly k).symm c) z =
      coeffV (2 ^ k) (![c, 0] - (Bfg (2 ^ k) t.1 t.2.1 t.2.2.1 t.2.2.2).mulVec (phiTow k z)) := by
  funext x
  rcases x with i | i
  · simp only [preimVec, Sum.elim_inl, coeffV]
    rw [← coeffZ_toPoly]
    congr 1
    simp [truBasis, phiTow, Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [preimVec, Sum.elim_inr, coeffV]
    rw [← coeffZ_toPoly]
    congr 1
    simp [truBasis, phiTow, Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `det B = f·G − g·F`, which is `q` for an NTRU trapdoor. -/
lemma detB_truBasis (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (hq : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = (q : Rz (2 ^ k))) :
    detB (truBasis k t) = (q : Rd k) := by
  apply (Rd.toPoly k).injective
  simp only [detB, truBasis, map_sub, map_mul, RingEquiv.apply_symm_apply, map_natCast,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hq]; ring

lemma isUnit_cast_q : IsUnit (Rd.cast k (q : Rd k)) := by
  rw [map_natCast]
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have h2 : IsUnit ((q : PolyQ ℝ k)) := by
    simpa using (isUnit_iff_ne_zero.2 hq).map (algebraMap ℝ (PolyQ ℝ k))
  simpa using h2.map (Qd.toPoly k).symm

/-- **`PreSmp(B, s, (c, 0))` as the FFO sampler** for the trapdoor `t = (f, g, F, G)`:
`ffoPreSmp B s c̃` (`z ← ffSampling(B⁻¹(c̃, 0), T_B)`, output `(c̃, 0) − Bz`) for `B = B_{f,g}` and
the integer lift `c̃` of `c`. -/
def preSmpFFO (s : ℝ) {SK : Type} (trap : SK → Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (sk : SK) (c : Rq (2 ^ k) q) : PMF (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ) :=
  ffoPreSmp (truBasis k (trap sk)) s ((Rd.toPoly k).symm (liftRz (2 ^ k) q c))

/-- **Lemma 3, second half.** `‖B_{f,g}‖_GS ≤ α√q`, with the Gram–Schmidt norm of
Definition 7: the maximum `ℓ₂` norm of the Gram–Schmidt vectors of the columns of `B_{f,g}` in the
coefficient embedding, in the natural order (column `(c, j)` is `X^j` times column `c` of
`B_{f,g}`, `natCol`). -/
def Lemma3GS (α : ℝ) (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) : Prop :=
  ⨆ col, ‖InnerProductSpace.gramSchmidt ℝ (natCol (castB (truBasis k t))) col‖ ≤ α * √(q : ℝ)

/-- With Lemma 3, `‖M_{2^k/1}(B)‖_GS ≤ α√q` for the norm `gsNormM` of Lemma 7. -/
lemma gsNormM_le_of_lemma3GS {α : ℝ} {t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)}
    (hGS : Lemma3GS k q α t) : gsNormM (castB (truBasis k t)) ≤ α * √(q : ℝ) := by
  rw [gsNormM_eq_natCol]; exact hGS

/-- **`D_{Λ(B)_{(c̃,0)},s}` is `D_{Λ_c}` of the instance.** For the trapdoor basis
`B = B_{f,g}` with Lemma 3, the coset Gaussian `D_{Λ(B)_{(c̃,0)},s}` of `Sampler/` is `dLat h c`. -/
theorem cosetGauss_eq_dLat (SK M Salt : Type) (β s : ℝ) (hs : 0 < s)
    (gen : PMF (SK × Rq (2 ^ k) q))
    (preSmp : SK → Rq (2 ^ k) q → PMF (Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ))
    (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) (h c : Rq (2 ^ k) q)
    (hL3 : Lemma3 (2 ^ k) q (liftRz (2 ^ k) q h) t.1 t.2.1 t.2.2.1 t.2.2.2) :
    discGaussCoset (2 ^ k) s (latB (truBasis k t))
        (synVec ((Rd.toPoly k).symm (liftRz (2 ^ k) q c))) =
      (falcon (2 ^ k) q SK M Salt β s hs gen preSmp).dLat h c := by
  classical
  have hr := range_e_of_lemma3 (2 ^ k) q h (liftRz (2 ^ k) q h) (redq_liftRz _ q h) _ _ _ _ hL3
    (phiTow k) (phiTow_surjective k)
    (fun c => preimVec (truBasis k t) ((Rd.toPoly k).symm (liftRz (2 ^ k) q c)))
    (fun c z => preimVec_eq_coeffV k t (liftRz (2 ^ k) q c) z) c
  rw [← latGauss_fibre_eq_dLat (2 ^ k) q SK M Salt β s hs gen preSmp h c, discGaussCoset]
  congr 1
  funext v
  have hv : v - synVec ((Rd.toPoly k).symm (liftRz (2 ^ k) q c)) ∈ latB (truBasis k t) ↔
      ntruEval (2 ^ k) q h v = c := by
    rw [mem_cosetB_iff]
    have : v ∈ Set.range (preimVec (truBasis k t) ((Rd.toPoly k).symm (liftRz (2 ^ k) q c))) ↔
        v ∈ ntruEval (2 ^ k) q h ⁻¹' {c} := by rw [hr]
    simpa using this
  by_cases h1 : ntruEval (2 ^ k) q h v = c
  · rw [ite_eq_left (hv.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h2 => h1 (hv.1 h2)), ite_eq_right h1]

/-- `det B_{f,g} = f·G − g·F = q` is a unit of `Q(k)`. -/
lemma isUnit_detB (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (hdet : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = (q : Rz (2 ^ k))) :
    IsUnit (Rd.cast k (detB (truBasis k t))) := by
  rw [detB_truBasis k q _ hdet]; exact isUnit_cast_q k q

end Falcon
