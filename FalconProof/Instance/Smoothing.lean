import FalconProof.Instance.PreSmp
import FalconProof.Cited.GPV08
import FalconProof.Lattice.Cor2

/-!
# `η_ε(Λ_{h,q}) ≤ α√q · η_ε(ℤ^{2n})` from Lemma 3 and [GPV08, Lemma 3.1]

Section 4.1 sets `s ≥ η_ε(ℤ^{2n}) · α√q` and uses `s ≥ η_ε(Λ_{h,q})` (Corollary 2, Lemma 5). With
Lemma 3 (`B_h` and `B_{f,g}` are bases of the same lattice, `‖B_{f,g}‖_GS ≤ α√q`) and
[GPV08, Lemma 3.1] (`η_ε(Λ) ≤ ‖B̃‖ · η_ε(ℤⁿ)`, `gpv08_lemma31`) the first gives the second
(`smoothingL_ntruLat_le`):

* the columns of `B_{f,g}` in the coefficient embedding, in the natural order of Definition 7
  (`natCol`, carried to `ℝ^{n ⊕ n}` by `toSum`), lie in `Λ_{h,q}` (`toSum_natCol_mem`, Lemma 3);
* they are linearly independent (`linearIndependent_natCol`): `det B_{f,g} = q` makes
  `B_{f,g}†B_{f,g}` positive definite, so the Gram–Schmidt vectors of `M_{2^k/1}(B)` have
  positive `ℓ₂` norms (`gs_leaves`, `leaves_pos`), and its columns are those of `natCol` permuted
  (`MBcol_eq_natCol`);
* their Gram–Schmidt norm is `‖B_{f,g}‖_GS` of Definition 7 (`gramSchmidt_map`).
-/

open Real

noncomputable section

namespace Falcon

/-- `(r, i) ↦ inl i` for `r = 0` and `inr i` for `r = 1`. -/
def rowSum (n : ℕ) : Fin 2 × Fin n ≃ Fin n ⊕ Fin n where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (Prod.mk 0) (Prod.mk 1)
  left_inv := by rintro ⟨c, i⟩; fin_cases c <;> rfl
  right_inv := by rintro (i | i) <;> rfl

/-- `ℝ^{2 × n} ≅ ℝ^{n ⊕ n}`, an isometry. -/
def toSum (n : ℕ) : EuclideanSpace ℝ (Fin 2 × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (rowSum n)

/-- A family whose Gram–Schmidt vectors are all nonzero is linearly independent. -/
lemma linearIndependent_of_gramSchmidt_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (f : Fin m → E)
    (h : ∀ i, InnerProductSpace.gramSchmidt ℝ f i ≠ 0) : LinearIndependent ℝ f := by
  have hg : LinearIndependent ℝ (InnerProductSpace.gramSchmidt ℝ f) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero h
      fun i j hij => InnerProductSpace.gramSchmidt_orthogonal ℝ f hij
  rw [linearIndependent_iff_card_eq_finrank_span] at hg ⊢
  rw [hg, Set.finrank, Set.finrank, InnerProductSpace.span_gramSchmidt]

variable (k : ℕ) (q : ℕ) [NeZero q] [Fact (1 < q)]

lemma Rd.cast_gen : Rd.cast k (Rd.gen k) = Qd.gen k := (zlevel k).cast_ξ

lemma Rd.toPoly_gen : Rd.toPoly k (Rd.gen k) = AdjoinRoot.root _ := towEquiv_gen ZTower k

/-- The coefficients of `y X^j` for `y ∈ R(k)`. -/
lemma coefR_cast_mul_gen (y : Rd k) (j : ℕ) (i : Fin (2 ^ k)) :
    Qd.coefR k (Rd.cast k y * Qd.gen k ^ j) i =
      (coeffZ (2 ^ k) (Rd.toPoly k y * AdjoinRoot.root _ ^ j) i : ℝ) := by
  rw [← Rd.cast_gen, ← map_pow, ← map_mul, Qd.coefR_cast, ← coeffZ_toPoly, map_mul, map_pow,
    Rd.toPoly_gen]

/-- Column `(c, j)` of `B_{f,g}` in the coefficient embedding: the coefficients of `X^j b_c`. -/
def colV (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) (c : Fin 2) (j : Fin (2 ^ k)) :
    Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ :=
  coeffV (2 ^ k) ((Bfg (2 ^ k) t.1 t.2.1 t.2.2.1 t.2.2.2).mulVec
    (Pi.single c (AdjoinRoot.root _ ^ (j : ℕ))))

/-- The column `(c, j)` of `natCol B_{f,g}` is the coefficient vector `colV t c j`. -/
lemma toSum_natCol (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)) (c : Fin 2)
    (j : Fin (2 ^ k)) :
    (toSum (2 ^ k) (natCol (castB (truBasis k t)) (pc k (c, j)))).ofLp = zcast (colV k t c j) := by
  funext x
  rcases x with i | i <;> fin_cases c <;>
    simp [toSum, LinearIsometryEquiv.piLpCongrLeft_apply, rowSum, natCol, cvec, castB, truBasis,
      colV, coeffV, zcast, Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two, coefR_cast_mul_gen]

/-- With Lemma 3, every column of `B_{f,g}` lies in `Λ_{h,q}`. -/
lemma toSum_natCol_mem (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (h : Rq (2 ^ k) q) (hL3 : Lemma3 (2 ^ k) q (liftRz (2 ^ k) q h) t.1 t.2.1 t.2.2.1 t.2.2.2)
    (col : Fin (2 ^ (k + 1))) :
    (toSum (2 ^ k) (natCol (castB (truBasis k t)) col)).ofLp ∈ ntruLat (2 ^ k) q h := by
  obtain ⟨⟨c, j⟩, rfl⟩ := (pc k).surjective col
  rw [toSum_natCol, mem_ntruLat_iff]
  refine ⟨colV k t c j, rfl, ?_⟩
  set w := (Bfg (2 ^ k) t.1 t.2.1 t.2.2.1 t.2.2.2).mulVec
    (Pi.single c (AdjoinRoot.root _ ^ (j : ℕ)))
  have hmem : w ∈ latticeOf (2 ^ k) (Bh (2 ^ k) q (liftRz (2 ^ k) q h)) := by
    rw [hL3]; exact ⟨_, rfl⟩
  rw [latticeOf_Bh, Set.mem_ofPred_eq, redq_liftRz] at hmem
  have e : ∀ r, coeffEmb (2 ^ k) q (coeffZ (2 ^ k) (w r)) = redq (2 ^ k) q (w r) := fun r => by
    rw [← redq_coeffZ_symm, LinearEquiv.symm_apply_apply]
  change coeffEmb (2 ^ k) q (coeffZ (2 ^ k) (w 0)) + coeffEmb (2 ^ k) q (coeffZ (2 ^ k) (w 1)) * h = 0
  rw [e, e]
  exact hmem

/-- With `det B_{f,g} = q`, the columns of `B_{f,g}` are linearly independent. -/
lemma linearIndependent_natCol (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (hdet : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = (q : Rz (2 ^ k))) :
    LinearIndependent ℝ (toSum (2 ^ k) ∘ natCol (castB (truBasis k t))) := by
  set B := castB (truBasis k t)
  have hB := posDef_of_det (truBasis k t) (isUnit_detB k q t hdet)
  have hM : LinearIndependent ℝ (MBcol B) :=
    linearIndependent_of_gramSchmidt_ne_zero _ fun col h0 => by
      have := gs_leaves k B hB col
      rw [h0, norm_zero, zero_pow two_ne_zero] at this
      exact (leaves_pos k _ (ldlOk_of_posDef k B hB) col).ne' this.symm
  rw [MBcol_eq_natCol] at hM
  have h1 : LinearIndependent ℝ (natCol B ∘ blockPerm (bitRev k)) := by
    have := hM.map' (rowPerm (Fin 2) k).symm.toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
    simpa [Function.comp_def] using this
  have h2 : LinearIndependent ℝ (natCol B) := by
    have := h1.comp (blockPerm (bitRev k)).symm (blockPerm (bitRev k)).symm.injective
    simpa [Function.comp_def] using this
  exact h2.map' (toSum (2 ^ k)).toLinearEquiv.toLinearMap (LinearEquiv.ker _)

/-- **`η_ε(Λ_{h,q}) ≤ α√q · η_ε(ℤ^{2n})`** for a trapdoor with Lemma 3 (`hL3`, `hGS`) and
`f·G − g·F = q` (`hdet`), by [GPV08, Lemma 3.1] for the columns of `B_{f,g}`. -/
theorem smoothingL_ntruLat_le (t : Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))
    (h : Rq (2 ^ k) q) (hL3 : Lemma3 (2 ^ k) q (liftRz (2 ^ k) q h) t.1 t.2.1 t.2.2.1 t.2.2.2)
    {α : ℝ} (hGS : Lemma3GS k q α t)
    (hdet : t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = (q : Rz (2 ^ k))) {ε : ℝ} (hε : 0 < ε) :
    smoothingL (ntruLat (2 ^ k) q h) ε ≤ α * √(q : ℝ) * smoothingZn (Fin (2 * 2 ^ k)) ε := by
  have hcard : Fintype.card (Fin (2 ^ k) ⊕ Fin (2 ^ k)) = 2 ^ (k + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, pow_succ]; ring
  have hg := gpv08_lemma31 (ntruLat (2 ^ k) q h) (toSum (2 ^ k) ∘ natCol (castB (truBasis k t)))
    (linearIndependent_natCol k q t hdet) hcard (toSum_natCol_mem k q t h hL3) hε
  have hnorm : (⨆ j, ‖InnerProductSpace.gramSchmidt ℝ
      (toSum (2 ^ k) ∘ natCol (castB (truBasis k t))) j‖) =
      ⨆ j, ‖InnerProductSpace.gramSchmidt ℝ (natCol (castB (truBasis k t))) j‖ := by
    congr 1; funext j
    rw [gramSchmidt_map, LinearIsometryEquiv.norm_map]
  rw [hnorm, smoothingZn_eq_of_card (ι := Fin (2 ^ (k + 1))) (κ := Fin (2 * 2 ^ k))
    (by simp [pow_succ, mul_comm]) ε] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right hGS (Real.sInf_nonneg fun x hx => hx.1.le))

end Falcon
