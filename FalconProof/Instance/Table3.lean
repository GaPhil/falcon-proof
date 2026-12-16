import FalconProof.Instance.ParamSets
import FalconProof.Instance.Smoothing
import FalconProof.Cited.TailFalcon
import FalconProof.Lattice.Cor2
import FalconProof.Params.Sec54SUF

/-!
# Table 3 for the concrete scheme

CoreFalcon⁺ over `R_q = ℤ_q[X]/(Xⁿ + 1)` for `n = 2^k` (`falcon`), with the FFO sampler as
`PreSmp` (`preSmpFFO`). The hypotheses of `Scheme.table3_512_64`, `Scheme.table3_512_58` and
`Scheme.table3_1024_64` on the samplers are proved for it:

* `hru`, Corollary 2 for the Gaussian `D_{ℤ^{2n},s}` (`cor2_falcon`, from `cor2`), for
  `s ≥ η_ε(Λ_{h,q})`;
* `hP` and `hrp`, Lemma 7 and Corollary 1 for `PreSmp` (`falconP_lemma7`, `falconP_cor1`), from
  `lemma7` and `cor1` with Lemma 3 and `s ≥ η_ε(ℤ^{2n}) · α√q`;
* `hL2`, Lemma 2 for the coset `Λ_{h,q} + t = f_h⁻¹(c)` (`falcon_lemma2`), for
  `β ≥ 1.1 · s · √(2n)`;
* `hL5`, Lemma 5 for `Λ_{h,q}` and for `Λ_{h,q} + t` (`falcon_lemma5`), for `s ≥ η_ε(Λ_{h,q})`,
  with `K = (√(2π) s)^{2n} / det(Λ_{h,q})`.

For Falcon⁺-512 and Falcon⁺-1024 (`falconP`, `Instance/ParamSets.lean`) the parameters are fixed:
`s ≥ η_ε(ℤ^{2n}) · α√q` is Lemma 4 (`falconS_ge`), `β = 1.1 · s · √(2n)` by definition, and
`s ≥ η_ε(Λ_{h,q})` follows from Lemma 3 and [GPV08, Lemma 3.1] (`smoothNtru_of_lemma3`). The
remaining hypotheses of `lemma12_512_falcon`, `lemma12_1024_falcon` and `table3_512_64_falcon`,
`table3_512_58_falcon`, `table3_1024_64_falcon` are Lemma 3 (`TpdGenLemma3`, proved for
`falconTpdGen` in `Instance/TpdGen.lean`), the query bounds and the R-ISIS assumption.
`sec54_suf_512_64_falcon`, `sec54_suf_512_58_falcon` and `sec54_suf_1024_64_falcon` (strong
unforgeability, `Params/Sec54SUF.lean`) take in addition the R-SPISIS assumption.
-/

open scoped ENNReal
open Real Finset ZLattice

noncomputable section

namespace Falcon

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

/-! ### Corollary 2 -/

/-- **Corollary 2 for the concrete scheme.** For `h ∈ R_q`, `a ≥ 2`, `ε ∈ (0, 1/2)` and
`s ≥ η_ε(Λ_{h,q})`, `R_a(U(R_q) ‖ f_h(D_{ℤ^{2n},s})) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem cor2_falcon (h : Rq n q) {s ε a : ℝ} (hs : 0 < s) (ha : 2 ≤ a) (hε : 0 < ε)
    (hε1 : ε < 1 / 2) (hη : smoothingL (ntruLat n q h) ε ≤ s) :
    prenyi a (PMF.uniformOfFintype (Rq n q)) ((gaussPMF hs).map (ntruEval n q h)) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  have hU : (FinDist.uniform (Rq n q)).toPMF = PMF.uniformOfFintype (Rq n q) :=
    PMF.ext fun x => by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top (PMF.uniformOfFintype (Rq n q)) x),
        FinDist.toPMF_toReal]
      simp [PMF.uniformOfFintype_apply, FinDist.uniform]
  have hQ : (syndromeDist hs (ntruEval n q h)).toPMF = (gaussPMF hs).map (ntruEval n q h) :=
    PMF.ext fun x => by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ x),
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top ((gaussPMF hs).map (ntruEval n q h)) x),
        FinDist.toPMF_toReal, gaussPMF_map_toReal]
  rw [← hU, ← hQ]
  exact cor2 n q h hs ha hε hε1 hη

/-! ### Lemmas 2 and 5 for `D_{Λ_c}` -/

/-- The coset `f_h⁻¹(f_h(t))` is the fibre of `x ↦ A x mod q` over `A t`, for `A = [I | A(h)]`. -/
lemma fibreMass_ntruEval (pk : Rq n q) (s : ℝ) (t : Fin n ⊕ Fin n → ℤ) :
    fibreMass (ntruEval n q pk) s (ntruEval n q pk t) =
      fibreMass (synd (ntruMat n q pk)) s (synd (ntruMat n q pk) t) := by
  set e := (coeffBasis n (ZMod q)).equivFun.toEquiv
  have hfe : ∀ v, e (ntruEval n q pk v) = synd (ntruMat n q pk) v := equivFun_ntruEval n q pk
  rw [← fibreMass_comp_equiv e (ntruEval n q pk) s (ntruEval n q pk t)]
  congr 1
  · exact funext hfe
  · exact hfe t

/-- **Lemma 2 for `D_{Λ_c}`.** For `β ≥ 1.1 · s · √(2n)`,
`Pr_{v ← D_{Λ_c}}[‖v‖₂ > β] ≤ ρ_s(Λ_{h,q}) / ρ_s(Λ_{h,q} + t) · (1.1² e^{1-1.1²})^{n}`, where
`Λ_{h,q} + t = f_h⁻¹(c)`, so that `ρ_s(Λ_{h,q} + t) = ρ_s(f_h⁻¹(c))`. -/
theorem falcon_lemma2 {SK M Salt : Type} (β s : ℝ) (hs : 0 < s) (gen : PMF (SK × Rq n q))
    (preSmp : SK → Rq n q → PMF (Fin n ⊕ Fin n → ℤ)) (hβ : 11 / 10 * s * √(2 * n) ≤ β)
    (pk c : Rq n q) :
    ((falcon n q SK M Salt β s hs gen preSmp).dLat pk c).toOuterMeasure
        {v | (falcon n q SK M Salt β s hs gen preSmp).short v = false} ≤
      ENNReal.ofReal ((∑' v : ntruLat n q pk, rhoR s (v : Fin n ⊕ Fin n → ℝ)) /
          fibreMass (ntruEval n q pk) s c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * n)) := by
  refine dLat_tail_le_of n q β s hs gen preSmp pk c _ fun t ht => ?_
  have hcard : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; ring
  have hT := tail_qary_lemma2 (ntruMat n q pk) (τ := 11 / 10) (β := β) hs (by norm_num)
    (by rw [hcard]; exact hβ) t
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hT
  rw [← ht, fibreMass_ntruEval]
  exact hT

/-- **Lemma 5 for `Λ_{h,q}` and `Λ_{h,q} + t`.** For `0 < ε < 1` and `s ≥ η_ε(Λ_{h,q})`, both
`ρ_s(Λ_{h,q})` and `ρ_s(f_h⁻¹(c)) = ρ_s(Λ_{h,q} + t)` lie in `[1-ε, 1+ε] · K` for
`K = (√(2π) s)^{2n} / det(Λ_{h,q})`. -/
theorem falcon_lemma5 (pk c : Rq n q) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε1 : ε < 1)
    (hη : smoothingL (ntruLat n q pk) ε ≤ s) :
    (1 - ε) * ((√(2 * π) * s) ^ Fintype.card (Fin n ⊕ Fin n) / covolume (ntruLat n q pk)) ≤
        ∑' v : ntruLat n q pk, rhoR s (v : Fin n ⊕ Fin n → ℝ) ∧
      ∑' v : ntruLat n q pk, rhoR s (v : Fin n ⊕ Fin n → ℝ) ≤
        (1 + ε) * ((√(2 * π) * s) ^ Fintype.card (Fin n ⊕ Fin n) / covolume (ntruLat n q pk)) ∧
      (1 - ε) * ((√(2 * π) * s) ^ Fintype.card (Fin n ⊕ Fin n) / covolume (ntruLat n q pk)) ≤
        fibreMass (ntruEval n q pk) s c ∧
      fibreMass (ntruEval n q pk) s c ≤
        (1 + ε) * ((√(2 * π) * s) ^ Fintype.card (Fin n ⊕ Fin n) / covolume (ntruLat n q pk)) := by
  obtain ⟨t, rfl⟩ := ntruEval_surj n q pk c
  have h0 := lemma5 (ntruLat n q pk) hs hε hε1 hη 0
  have ht := lemma5 (ntruLat n q pk) hs hε hε1 hη (-zcast t)
  simp only [sub_zero] at h0
  rw [fibreMass_ntruEval, fibreMass_eq_qary]
  exact ⟨h0.1, h0.2, ht.1, ht.2⟩

/-! ### Falcon⁺-512 and Falcon⁺-1024 -/

/-- `ρ_s(Λ_{h,q})`. -/
def rhoNtru (n q : ℕ) [NeZero n] [NeZero q] [Fact (1 < q)] (s : ℝ) (h : Rq n q) : ℝ :=
  ∑' v : ntruLat n q h, rhoR s (v : Fin n ⊕ Fin n → ℝ)

/-- `K = (√(2π) s)^{2n} / det(Λ_{h,q})`. -/
def kNtru (n q : ℕ) [NeZero n] [NeZero q] [Fact (1 < q)] (s : ℝ) (h : Rq n q) : ℝ :=
  (√(2 * π) * s) ^ Fintype.card (Fin n ⊕ Fin n) / covolume (ntruLat n q h)

section Generic

variable {SK M Salt : Type} (k lam : ℕ) [NeZero lam] (gen : PMF (SK × Rq (2 ^ k) 12289))
  (trap : SK → Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))

/-- **Lemma 7 for `falconP`.** For `ε < 1/4` and a key for which Lemma 3 holds,
`δ_RE(PreSmp(c), D_{Λ_c}) ≤ 2ε/(1-ε)`. -/
theorem falconP_lemma7 (hε14 : falconEps lam < 1 / 4) (key : SK × Rq (2 ^ k) 12289)
    (hL3 : Lemma3 (2 ^ k) 12289 (liftRz (2 ^ k) 12289 key.2) (trap key.1).1 (trap key.1).2.1
      (trap key.1).2.2.1 (trap key.1).2.2.2)
    (hGS : Lemma3GS k 12289 (117 / 100) (trap key.1))
    (hdet : (trap key.1).1 * (trap key.1).2.2.2 - (trap key.1).2.1 * (trap key.1).2.2.1 =
      ((12289 : ℕ) : Rz (2 ^ k))) (c : Rq (2 ^ k) 12289) :
    PRelErrLe ((falconP k lam SK M Salt gen trap).preSmp key.1 c)
      ((falconP k lam SK M Salt gen trap).dLat key.2 c)
      (2 * falconEps lam / (1 - falconEps lam)) := by
  have hε0 := falconEps_pos lam
  have h := lemma7 (truBasis k (trap key.1)) (isUnit_detB k 12289 _ hdet)
    (falconS_pos (2 ^ k) hε0) hε0 hε14
    ((mul_le_mul_of_nonneg_left (gsNormM_le_of_lemma3GS k 12289 hGS)
      (Real.sInf_nonneg fun x hx => hx.1.le)).trans (falconS_ge _ hε0 (by linarith)))
    ((Rd.toPoly k).symm (liftRz (2 ^ k) 12289 c))
  rw [cosetGauss_eq_dLat k 12289 SK M Salt _ _ (falconS_pos (2 ^ k) hε0) gen
    (preSmpFFO k 12289 (falconS (2 ^ k) (falconEps lam)) trap) (trap key.1) key.2 c hL3] at h
  exact PRelErrLe_of_pRelErr_le (div_nonneg (by linarith) (by linarith)) h.1
    (h.2.1.trans (ENNReal.ofReal_le_ofReal h.2.2))

/-- **Corollary 1 for `falconP`.** Under the hypotheses of `falconP_lemma7`, for `a ≥ 2`,
`R_a(PreSmp(c) ‖ D_{Λ_c}) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem falconP_cor1 (hε14 : falconEps lam < 1 / 4) {a : ℝ} (ha : 2 ≤ a)
    (key : SK × Rq (2 ^ k) 12289)
    (hL3 : Lemma3 (2 ^ k) 12289 (liftRz (2 ^ k) 12289 key.2) (trap key.1).1 (trap key.1).2.1
      (trap key.1).2.2.1 (trap key.1).2.2.2)
    (hGS : Lemma3GS k 12289 (117 / 100) (trap key.1))
    (hdet : (trap key.1).1 * (trap key.1).2.2.2 - (trap key.1).2.1 * (trap key.1).2.2.1 =
      ((12289 : ℕ) : Rz (2 ^ k))) (c : Rq (2 ^ k) 12289) :
    prenyi a ((falconP k lam SK M Salt gen trap).preSmp key.1 c)
        ((falconP k lam SK M Salt gen trap).dLat key.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * falconEps lam ^ 2 / (1 - falconEps lam) ^ 2) := by
  have hε0 := falconEps_pos lam
  have h := cor1 (truBasis k (trap key.1)) (isUnit_detB k 12289 _ hdet)
    (falconS_pos (2 ^ k) hε0) hε0 hε14 ha
    ((mul_le_mul_of_nonneg_left (gsNormM_le_of_lemma3GS k 12289 hGS)
      (Real.sInf_nonneg fun x hx => hx.1.le)).trans (falconS_ge _ hε0 (by linarith)))
    ((Rd.toPoly k).symm (liftRz (2 ^ k) 12289 c))
  rwa [cosetGauss_eq_dLat k 12289 SK M Salt _ _ (falconS_pos (2 ^ k) hε0) gen
    (preSmpFFO k 12289 (falconS (2 ^ k) (falconEps lam)) trap) (trap key.1) key.2 c hL3] at h

/-- **Lemma 2 for `falconP`**: `Pr_{D_{Λ_c}}[‖s‖₂ > β] ≤ ρ_s(Λ)/ρ_s(Λ+t) · (τ² e^{1-τ²})^n`. -/
theorem falconP_lemma2 (key : SK × Rq (2 ^ k) 12289) (c : Rq (2 ^ k) 12289) :
    ((falconP k lam SK M Salt gen trap).dLat key.2 c).toOuterMeasure
        {v | (falconP k lam SK M Salt gen trap).short v = false} ≤
      ENNReal.ofReal (rhoNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 /
          fibreMass (ntruEval (2 ^ k) 12289 key.2) (falconS (2 ^ k) (falconEps lam)) c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 2 ^ k)) :=
  falcon_lemma2 _ _ _ _ _ gen _ le_rfl key.2 c

/-- **Lemma 5 for `falconP`**, for `ε < 1` and `s ≥ η_ε(Λ_{h,q})`. -/
theorem falconP_lemma5 (hε1 : falconEps lam < 1) (key : SK × Rq (2 ^ k) 12289)
    (hη : smoothingL (ntruLat (2 ^ k) 12289 key.2) (falconEps lam) ≤
      falconS (2 ^ k) (falconEps lam)) (c : Rq (2 ^ k) 12289) :
    (1 - falconEps lam) * kNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 ≤
        rhoNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 ∧
      rhoNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 ≤
        (1 + falconEps lam) * kNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 ∧
      (1 - falconEps lam) * kNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 ≤
        fibreMass (ntruEval (2 ^ k) 12289 key.2) (falconS (2 ^ k) (falconEps lam)) c ∧
      fibreMass (ntruEval (2 ^ k) 12289 key.2) (falconS (2 ^ k) (falconEps lam)) c ≤
        (1 + falconEps lam) * kNtru (2 ^ k) 12289 (falconS (2 ^ k) (falconEps lam)) key.2 :=
  falcon_lemma5 _ _ key.2 c (falconS_pos _ (falconEps_pos lam)) (falconEps_pos lam) hε1 hη

lemma kNtru_pos (n q : ℕ) [NeZero n] [NeZero q] [Fact (1 < q)] {s : ℝ} (hs : 0 < s)
    (h : Rq n q) : 0 < kNtru n q s h := by
  unfold kNtru; have := covolume_pos (ntruLat n q h); positivity

lemma falconEps_128_eq : falconEps 128 = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold falconEps; norm_num

lemma falconEps_256_eq : falconEps 256 = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  unfold falconEps; norm_num

/-- Lemma 3 for the keys of `gen` (proved for `falconTpdGen`, `falconTpdGen_lemma3`): `B_h` and
`B_{f,g}` are bases of the same lattice, `‖B_{f,g}‖_GS ≤ α√q` with `α = 1.17`, and
`f·G − g·F = q`. -/
def TpdGenLemma3 : Prop :=
  ∀ key, gen key ≠ 0 →
    Lemma3 (2 ^ k) 12289 (liftRz (2 ^ k) 12289 key.2) (trap key.1).1 (trap key.1).2.1
      (trap key.1).2.2.1 (trap key.1).2.2.2 ∧
    Lemma3GS k 12289 (117 / 100) (trap key.1) ∧
    (trap key.1).1 * (trap key.1).2.2.2 - (trap key.1).2.1 * (trap key.1).2.2.1 =
      ((12289 : ℕ) : Rz (2 ^ k))

/-- `s ≥ η_ε(Λ_{h,q})` for the keys of `gen`. -/
def SmoothNtru : Prop :=
  ∀ key, gen key ≠ 0 →
    smoothingL (ntruLat (2 ^ k) 12289 key.2) (falconEps lam) ≤ falconS (2 ^ k) (falconEps lam)

/-- **`s ≥ η_ε(Λ_{h,q})` from Lemma 3.** For `ε < 1`, [GPV08, Lemma 3.1] with Lemma 3 gives
`η_ε(Λ_{h,q}) ≤ α√q · η_ε(ℤ^{2n})` (`smoothingL_ntruLat_le`), and Lemma 4 gives
`α√q · η_ε(ℤ^{2n}) ≤ s` (`falconS_ge`). -/
theorem smoothNtru_of_lemma3 (hL3 : TpdGenLemma3 k gen trap) (hε1 : falconEps lam < 1) :
    SmoothNtru k lam gen := fun key hk =>
  (smoothingL_ntruLat_le k 12289 (trap key.1) key.2 (hL3 key hk).1 (hL3 key hk).2.1
    (hL3 key hk).2.2 (falconEps_pos lam)).trans
    (by rw [mul_comm]; exact falconS_ge _ (falconEps_pos lam) hε1)

end Generic

section Concrete

variable {SK M Salt : Type}

/-- **Lemma 12, Falcon⁺-512.** For `falconP 9 128` (with Lemma 3 for its keys),
`p = p_PreSmp,β` satisfies
`argmin_{C_s} {C_s | ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ 2^-128} ≤ 2^64 + 2^50`. -/
theorem lemma12_512_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap) :
    sInf {Cs : ℕ | binomTerm (falconP 9 128 SK M Salt gen trap).pPreSmp.toReal Cs (2 ^ 64) ≤
      (2 : ℝ) ^ (-(128 : ℝ))} ≤ 2 ^ 64 + 2 ^ 50 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 : falconEps 128 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).lemma12_512 falconEps_128_eq
    (fun key hk c => falconP_lemma7 9 128 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 9) 12289 key.2) (falconS (2 ^ 9) (falconEps 128)) c)
    (fun key _ => kNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 9 128 gen trap key c)
    (fun key hk c => falconP_lemma5 9 128 (by linarith) key (hη key hk) c)

/-- **Lemma 12, Falcon⁺-1024.** As `lemma12_512_falcon` for `falconP 10 256`, `λ = 256`:
`argmin_{C_s} {…} ≤ 2^64 + 2^36`. -/
theorem lemma12_1024_falcon (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap) :
    sInf {Cs : ℕ | binomTerm (falconP 10 256 SK M Salt gen trap).pPreSmp.toReal Cs (2 ^ 64) ≤
      (2 : ℝ) ^ (-(256 : ℝ))} ≤ 2 ^ 64 + 2 ^ 36 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 256) 8 (by rw [falconEps_256_eq]; norm_num)
  have hε14 : falconEps 256 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 10 256 gen trap hL3 (by linarith)
  exact (falconP 10 256 SK M Salt gen trap).lemma12_1024 falconEps_256_eq
    (fun key hk c => falconP_lemma7 10 256 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 10) 12289 key.2) (falconS (2 ^ 10) (falconEps 256)) c)
    (fun key _ => kNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 10 256 gen trap key c)
    (fun key hk c => falconP_lemma5 10 256 (by linarith) key (hη key hk) c)

/-! ### Table 3 -/

variable [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]

/-- **Table 3, Falcon⁺-512 with `Q_s = 2^64`.** For Falcon⁺-512 (`falconP 9 128`: `n = 512`,
`q = 12289`, `ε = (2^64 · 128)^{-1/2}`, `s` and `β` as in the parameter table), with Lemma 3
for the keys of `TpdGen` (`hL3`) and the R-ISIS assumption
(`hISIS`): for every running time `t ≥ Q_s + Q_H`, `Adv^{UF-CMA}/t ≤ 2^-113`. -/
theorem table3_512_64_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hL3 : TpdGenLemma3 9 gen trap)
    (hISIS : (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 9 128 SK M Salt gen trap).redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconP 9 128 SK M Salt gen trap).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 : falconEps 128 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).table3_512_64 A QH ht hSalt hA
    falconEps_128_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 9 128 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 9 128 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 9) 12289 key.2) (falconS (2 ^ 9) (falconEps 128)) c)
    (fun key _ => kNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 9 128 gen trap key c)
    (fun key hk c => falconP_lemma5 9 128 (by linarith) key (hη key hk) c) hISIS

/-- **Table 3, Falcon⁺-512 with `Q_s = 2^58`.** As `table3_512_64_falcon`, with `Q_s = 2^58`:
`Adv^{UF-CMA}/t ≤ 2^-119`. -/
theorem table3_512_58_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    (hL3 : TpdGenLemma3 9 gen trap)
    (hISIS : (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 9 128 SK M Salt gen trap).redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconP 9 128 SK M Salt gen trap).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(119 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 : falconEps 128 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).table3_512_58 A QH ht hSalt hA
    falconEps_128_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 9 128 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 9 128 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 9) 12289 key.2) (falconS (2 ^ 9) (falconEps 128)) c)
    (fun key _ => kNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 9 128 gen trap key c)
    (fun key hk c => falconP_lemma5 9 128 (by linarith) key (hη key hk) c) hISIS

/-- **Table 3, Falcon⁺-1024 with `Q_s = 2^64`.** As `table3_512_64_falcon` for Falcon⁺-1024
(`falconP 10 256`: `n = 1024`, `ε = (2^64 · 256)^{-1/2}`): `Adv^{UF-CMA}/t ≤ 2^-255.99`. -/
theorem table3_1024_64_falcon (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (A : Scheme.Adversary (Rq (2 ^ 10) 12289) M Salt
      (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hL3 : TpdGenLemma3 10 gen trap)
    (hISIS : (falconP 10 256 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 10 256 SK M Salt gen trap).redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    (falconP 10 256 SK M Salt gen trap).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(25599 / 100 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 256) 8 (by rw [falconEps_256_eq]; norm_num)
  have hε14 : falconEps 256 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 10 256 gen trap hL3 (by linarith)
  exact (falconP 10 256 SK M Salt gen trap).table3_1024_64 A QH ht hSalt hA
    falconEps_256_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 10 256 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 10 256 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 10) 12289 key.2) (falconS (2 ^ 10) (falconEps 256)) c)
    (fun key _ => kNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 10 256 gen trap key c)
    (fun key hk c => falconP_lemma5 10 256 (by linarith) key (hη key hk) c) hISIS

/-! ### Section 5.4: strong unforgeability -/

/-- **Strong unforgeability of Falcon⁺-512 with `Q_s = 2^64`.** As `table3_512_64_falcon`, with
the R-SPISIS assumption (`hSPISIS`):
`Adv^{SUF-CMA}/t ≤ 2^-113` (`Scheme.sec54_suf_512_64`). -/
theorem sec54_suf_512_64_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hL3 : TpdGenLemma3 9 gen trap)
    (hISIS : (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 9 128 SK M Salt gen trap).redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : (falconP 9 128 SK M Salt gen trap).advSPISIS (2 ^ 64)
      ((falconP 9 128 SK M Salt gen trap).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconP 9 128 SK M Salt gen trap).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 : falconEps 128 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).sec54_suf_512_64 A QH ht hSalt hA
    falconEps_128_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 9 128 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 9 128 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 9) 12289 key.2) (falconS (2 ^ 9) (falconEps 128)) c)
    (fun key _ => kNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 9 128 gen trap key c)
    (fun key hk c => falconP_lemma5 9 128 (by linarith) key (hη key hk) c) hISIS hSPISIS

/-- **Strong unforgeability of Falcon⁺-512 with `Q_s = 2^58`.** As `sec54_suf_512_64_falcon`, with
`Q_s = 2^58`: `Adv^{SUF-CMA}/t ≤ 2^-118` (`Scheme.sec54_suf_512_58`). -/
theorem sec54_suf_512_58_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    (hL3 : TpdGenLemma3 9 gen trap)
    (hISIS : (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 9 128 SK M Salt gen trap).redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : (falconP 9 128 SK M Salt gen trap).advSPISIS (2 ^ 58)
      ((falconP 9 128 SK M Salt gen trap).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconP 9 128 SK M Salt gen trap).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(118 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 : falconEps 128 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).sec54_suf_512_58 A QH ht hSalt hA
    falconEps_128_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 9 128 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 9 128 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 9) 12289 key.2) (falconS (2 ^ 9) (falconEps 128)) c)
    (fun key _ => kNtru (2 ^ 9) 12289 (falconS (2 ^ 9) (falconEps 128)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 9 128 gen trap key c)
    (fun key hk c => falconP_lemma5 9 128 (by linarith) key (hη key hk) c) hISIS hSPISIS

/-- **Strong unforgeability of Falcon⁺-1024 with `Q_s = 2^64`.** As `sec54_suf_512_64_falcon` for
Falcon⁺-1024 (`falconP 10 256`): `Adv^{SUF-CMA}/t ≤ 2^-254` (`Scheme.sec54_suf_1024_64`). -/
theorem sec54_suf_1024_64_falcon (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (A : Scheme.Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289)
      (Fin (2 ^ 10) → ℤ)) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hL3 : TpdGenLemma3 10 gen trap)
    (hISIS : (falconP 10 256 SK M Salt gen trap).advISIS (QH + 1)
      ((falconP 10 256 SK M Salt gen trap).redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ))))
    (hSPISIS : (falconP 10 256 SK M Salt gen trap).advSPISIS (2 ^ 64)
      ((falconP 10 256 SK M Salt gen trap).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    (falconP 10 256 SK M Salt gen trap).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(254 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 256) 8 (by rw [falconEps_256_eq]; norm_num)
  have hε14 : falconEps 256 < 1 / 4 := by nlinarith
  have hη := smoothNtru_of_lemma3 10 256 gen trap hL3 (by linarith)
  exact (falconP 10 256 SK M Salt gen trap).sec54_suf_1024_64 A QH ht hSalt hA
    falconEps_256_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))
    (fun a ha key hk c => falconP_cor1 10 256 gen trap hε14 ha key (hL3 key hk).1
      (hL3 key hk).2.1 (hL3 key hk).2.2 c)
    (fun key hk c => falconP_lemma7 10 256 gen trap hε14 key (hL3 key hk).1 (hL3 key hk).2.1
      (hL3 key hk).2.2 c)
    (fun key _ => rhoNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key c => fibreMass (ntruEval (2 ^ 10) 12289 key.2) (falconS (2 ^ 10) (falconEps 256)) c)
    (fun key _ => kNtru (2 ^ 10) 12289 (falconS (2 ^ 10) (falconEps 256)) key.2)
    (fun key _ _ => kNtru_pos _ _ (falconS_pos _ hε0) key.2)
    (fun key _ c => falconP_lemma2 10 256 gen trap key c)
    (fun key hk c => falconP_lemma5 10 256 (by linarith) key (hη key hk) c) hISIS hSPISIS

end Concrete

end Falcon
