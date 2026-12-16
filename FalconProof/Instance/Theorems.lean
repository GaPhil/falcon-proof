import FalconProof.Instance.Table3
import FalconProof.Falcon.Theorem2

/-!
# Theorems 1 and 2 and Remark 1 for Falcon⁺-512 and Falcon⁺-1024

For `falconP k λ` (CoreFalcon⁺ over `R_q`, `n = 2^k`, `q = 12289`, the parameters of the
parameter table and the FFO sampler as `PreSmp`):

* `rPcoset`: `r_p = max R_{a_p}(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)},s})` with the discrete
  Gaussian on the lattice coset `Λ(B_{f,g}) + (c, 0)`; by Lemma 3 it is `r_p` of the scheme
  (`rP_eq_rPcoset`, from `discGaussCoset_eq_dLat`).
* `rU_le`, `rP_le`: Corollaries 2 and 1 give `r_u, r_p ≤ 1 + 2aε²/(1-ε)²` for `a ≥ 2`;
  `rU_ne_top`, `rP_ne_top`: both are finite for every `a > 1`, since
  `R_a ≤ R_2` for `a < 2` (`prenyi_mono`).
* `theorem1_falconP`, `remark1_falconP`, `theorem2_falconP`, and their instances for
  Falcon⁺-512 (`falconP 9 128`) and Falcon⁺-1024 (`falconP 10 256`). The advantages are those of
  the uncapped signing loop (`advUFlim`, `advUFstarLim`, `advSUFlim`); by `advUF_tendsto`
  (`Falcon/Uncapped.lean`) `advUFlim` is the advantage in the uncapped game when
  `p_PreSmp,β > 0`. The R-ISIS reduction is the single adversary `B = redB A C_s (C_s + 1)`.
* `cor3_falcon`–`cor6_falcon`: Corollaries 3–6 for Falcon⁺-512 and Falcon⁺-1024, with the bounds
  of Corollaries 1 and 2 proved for the scheme.

The hypotheses left are Lemma 3 (`TpdGenLemma3`, proved for `falconTpdGen` in
`Instance/TpdGen.lean`; it gives `s ≥ η_ε(Λ_{h,q})`,
`smoothNtru_of_lemma3`) and the query bounds.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

open Scheme

section Generic

variable {SK M Salt : Type} [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Inhabited Salt] (k lam : ℕ) [NeZero lam] (gen : PMF (SK × Rq (2 ^ k) 12289))
  (trap : SK → Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k))

/-- `r_p = max_{(B, ·) ∈ TpdGen, c ∈ R_q} R_a(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)},s})`, with
`D_{Λ(B)_{(c,0)},s}` the discrete Gaussian on the coset `Λ(B_{f,g}) + (c, 0)`. -/
def rPcoset (a : ℝ) : ℝ≥0∞ :=
  ⨆ key ∈ gen.support, ⨆ c, prenyi a
    (preSmpFFO k 12289 (falconS (2 ^ k) (falconEps lam)) trap key.1 c)
    (discGaussCoset (2 ^ k) (falconS (2 ^ k) (falconEps lam))
      (latticeV (2 ^ k) (Bfg (2 ^ k) (trap key.1).1 (trap key.1).2.1 (trap key.1).2.2.1
        (trap key.1).2.2.2)) (coeffV (2 ^ k) ![liftRz (2 ^ k) 12289 c, 0]))

/-- By Lemma 3, `r_p` of the scheme is `r_p` over the lattice-coset Gaussian. -/
theorem rP_eq_rPcoset (hL3 : TpdGenLemma3 k gen trap) (a : ℝ) :
    (falconP k lam SK M Salt gen trap).rP a = rPcoset k lam gen trap a := by
  refine iSup_congr fun key => iSup_congr fun hk => iSup_congr fun c => ?_
  have h := discGaussCoset_eq_dLat (2 ^ k) 12289 SK M Salt
    (falconBeta (2 ^ k) (falconS (2 ^ k) (falconEps lam))) (falconS (2 ^ k) (falconEps lam))
    (falconS_pos _ (falconEps_pos lam)) gen
    (preSmpFFO k 12289 (falconS (2 ^ k) (falconEps lam)) trap)
    (liftRz (2 ^ k) 12289 key.2) _ _ _ _ (hL3 key ((PMF.mem_support_iff _ _).1 hk)).1 c
  rw [redq_liftRz] at h
  exact congrArg _ h.symm

/-- **Corollary 2: `r_u` is finite.** For `ε < 1/2`, `a ≥ 2` and `s ≥ η_ε(Λ_{h,q})`,
`r_u ≤ 1 + 2aε²/(1-ε)²`. -/
theorem rU_le (hε12 : falconEps lam < 1 / 2) (hη : SmoothNtru k lam gen) {a : ℝ} (ha : 2 ≤ a) :
    (falconP k lam SK M Salt gen trap).rU a ≤
      ENNReal.ofReal (1 + 2 * a * falconEps lam ^ 2 / (1 - falconEps lam) ^ 2) :=
  iSup₂_le fun key hk => cor2_falcon _ _ key.2 (falconS_pos _ (falconEps_pos lam)) ha
    (falconEps_pos lam) hε12 (hη key ((PMF.mem_support_iff _ _).1 hk))

/-- **Corollary 1: `r_p` is finite.** For `ε < 1/4`, `a ≥ 2` and Lemma 3,
`r_p ≤ 1 + 2aε²/(1-ε)²`. -/
theorem rP_le (hε14 : falconEps lam < 1 / 4) (hL3 : TpdGenLemma3 k gen trap) {a : ℝ}
    (ha : 2 ≤ a) :
    (falconP k lam SK M Salt gen trap).rP a ≤
      ENNReal.ofReal (1 + 2 * a * falconEps lam ^ 2 / (1 - falconEps lam) ^ 2) :=
  iSup₂_le fun key hk => iSup_le fun c => by
    have hk' := (PMF.mem_support_iff _ _).1 hk
    exact falconP_cor1 k lam gen trap hε14 ha key (hL3 key hk').1 (hL3 key hk').2.1
      (hL3 key hk').2.2 c

/-- `r_u` is finite at every order `a > 1`: Corollary 2 at every order `a ≥ 2` (`cor2_falcon`),
and `R_a ≤ R_2` for `a < 2` (`rU_fin`). -/
theorem rU_ne_top (hε12 : falconEps lam < 1 / 2) (hη : SmoothNtru k lam gen) {a : ℝ}
    (ha : 1 < a) : (falconP k lam SK M Salt gen trap).rU a ≠ ⊤ :=
  ((falconP k lam SK M Salt gen trap).rU_fin (fun b hb key hk => cor2_falcon _ _ key.2
    (falconS_pos _ (falconEps_pos lam)) hb (falconEps_pos lam) hε12 (hη key hk)) ha).1

/-- `r_p` is finite at every order `a > 1`: Corollary 1 at every order `a ≥ 2` (`falconP_cor1`),
and `R_a ≤ R_2` for `a < 2` (`rP_fin`). -/
theorem rP_ne_top (hε14 : falconEps lam < 1 / 4) (hL3 : TpdGenLemma3 k gen trap) {a : ℝ}
    (ha : 1 < a) : (falconP k lam SK M Salt gen trap).rP a ≠ ⊤ :=
  ((falconP k lam SK M Salt gen trap).rP_fin (fun b hb key hk c => falconP_cor1 k lam gen trap
    hε14 hb key (hL3 key hk).1 (hL3 key hk).2.1 (hL3 key hk).2.2 c) ha).1

/-- **Theorem 1 for `falconP k λ`.** For `ε < 1/4`, orders `a_u, a_p > 1`, Lemma 3 (`hL3`), and
every adversary with at most `Q_s` signing and `Q_H` RO queries,
`Adv^{UF-CMA}` is at most the bound of Theorem 1 with `r_p` over `D_{Λ(B)_{(c,0)},s}`. -/
theorem theorem1_falconP (hε14 : falconEps lam < 1 / 4) (hL3 : TpdGenLemma3 k gen trap)
    (A : Adversary (Rq (2 ^ k) 12289) M Salt (Rq (2 ^ k) 12289) (Fin (2 ^ k) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP k lam SK M Salt gen trap).advUFlim A ≤
        ((falconP k lam SK M Salt gen trap).rU au ^ Cs * (rPcoset k lam gen trap ap ^ Cs *
          (falconP k lam SK M Salt gen trap).advISIS (QH + 1)
            ((falconP k lam SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP k lam SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  have hη := smoothNtru_of_lemma3 k lam gen trap hL3 (by linarith)
  rw [← rP_eq_rPcoset (M := M) (Salt := Salt) k lam gen trap hL3]
  exact (falconP k lam SK M Salt gen trap).theorem1_ufcma A Cs Qs QH (by linarith) (by linarith)
    hA (rU_ne_top k lam gen trap (by linarith) hη hau)
    (rP_ne_top k lam gen trap hε14 hL3 hap)

/-- **Remark 1 for `falconP k λ`.** As `theorem1_falconP`, for `Adv^{UF-CMA⋆}`. -/
theorem remark1_falconP (hε14 : falconEps lam < 1 / 4) (hL3 : TpdGenLemma3 k gen trap)
    (A : Adversary (Rq (2 ^ k) 12289) M Salt (Rq (2 ^ k) 12289) (Fin (2 ^ k) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP k lam SK M Salt gen trap).advUFstarLim A ≤
        ((falconP k lam SK M Salt gen trap).rU au ^ Cs * (rPcoset k lam gen trap ap ^ Cs *
          (falconP k lam SK M Salt gen trap).advISIS (QH + 1)
            ((falconP k lam SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP k lam SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  have hη := smoothNtru_of_lemma3 k lam gen trap hL3 (by linarith)
  rw [← rP_eq_rPcoset (M := M) (Salt := Salt) k lam gen trap hL3]
  exact (falconP k lam SK M Salt gen trap).remark1 A Cs Qs QH (by linarith) (by linarith)
    hA (rU_ne_top k lam gen trap (by linarith) hη hau)
    (rP_ne_top k lam gen trap hε14 hL3 hap)

/-- **Theorem 2 for `falconP k λ`.** As `theorem1_falconP`, for `Adv^{SUF-CMA}`. -/
theorem theorem2_falconP (hε14 : falconEps lam < 1 / 4) (hL3 : TpdGenLemma3 k gen trap)
    (A : Adversary (Rq (2 ^ k) 12289) M Salt (Rq (2 ^ k) 12289) (Fin (2 ^ k) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP k lam SK M Salt gen trap).advSUFlim A ≤
      ((falconP k lam SK M Salt gen trap).rU au ^ Cs * (rPcoset k lam gen trap ap ^ Cs *
          (falconP k lam SK M Salt gen trap).advISIS (QH + 1)
            ((falconP k lam SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
        + binomCdf (falconP k lam SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (rPcoset k lam gen trap ap ^ Cs *
            ((falconP k lam SK M Salt gen trap).advSPISIS Qs
              ((falconP k lam SK M Salt gen trap).redC A) +
              binomCdf (falconP k lam SK M Salt gen trap).pPreSmp Cs (Qs + 1))) ^ ((ap - 1) / ap)
        + binomCdf (falconP k lam SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) (falconP k lam SK M Salt gen trap).pPreSmp Qs QH := by
  have hη := smoothNtru_of_lemma3 k lam gen trap hL3 (by linarith)
  rw [← rP_eq_rPcoset (M := M) (Salt := Salt) k lam gen trap hL3]
  exact (falconP k lam SK M Salt gen trap).theorem2_sufcma A Cs Qs QH (by linarith)
    (by linarith) hA
    (rU_ne_top k lam gen trap (by linarith) hη hau)
    (rP_ne_top k lam gen trap hε14 hL3 hap)

end Generic

/-! ### Falcon⁺-512 and Falcon⁺-1024 -/

lemma falconEps_128_lt : falconEps 128 < 1 / 4 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  nlinarith

lemma falconEps_256_lt : falconEps 256 < 1 / 4 := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := falconEps 256) 8 (by rw [falconEps_256_eq]; norm_num)
  nlinarith

variable {SK M Salt : Type} [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Inhabited Salt]

/-- **Theorem 1, Falcon⁺-512.** `theorem1_falconP` for `falconP 9 128`. -/
theorem theorem1_falcon512 (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap)
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 9 128 SK M Salt gen trap).advUFlim A ≤
        ((falconP 9 128 SK M Salt gen trap).rU au ^ Cs * (rPcoset 9 128 gen trap ap ^ Cs *
          (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 9 128 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP 9 128 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  theorem1_falconP 9 128 gen trap falconEps_128_lt hL3 A Cs Qs QH hau hap hA

/-- **Theorem 1, Falcon⁺-1024.** `theorem1_falconP` for `falconP 10 256`. -/
theorem theorem1_falcon1024 (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap)
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 10 256 SK M Salt gen trap).advUFlim A ≤
        ((falconP 10 256 SK M Salt gen trap).rU au ^ Cs * (rPcoset 10 256 gen trap ap ^ Cs *
          (falconP 10 256 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 10 256 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP 10 256 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  theorem1_falconP 10 256 gen trap falconEps_256_lt hL3 A Cs Qs QH hau hap hA

/-- **Remark 1, Falcon⁺-512.** `remark1_falconP` for `falconP 9 128`. -/
theorem remark1_falcon512 (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap)
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 9 128 SK M Salt gen trap).advUFstarLim A ≤
        ((falconP 9 128 SK M Salt gen trap).rU au ^ Cs * (rPcoset 9 128 gen trap ap ^ Cs *
          (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 9 128 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP 9 128 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  remark1_falconP 9 128 gen trap falconEps_128_lt hL3 A Cs Qs QH hau hap hA

/-- **Remark 1, Falcon⁺-1024.** `remark1_falconP` for `falconP 10 256`. -/
theorem remark1_falcon1024 (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap)
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 10 256 SK M Salt gen trap).advUFstarLim A ≤
        ((falconP 10 256 SK M Salt gen trap).rU au ^ Cs * (rPcoset 10 256 gen trap ap ^ Cs *
          (falconP 10 256 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 10 256 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconP 10 256 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  remark1_falconP 10 256 gen trap falconEps_256_lt hL3 A Cs Qs QH hau hap hA

/-- **Theorem 2, Falcon⁺-512.** `theorem2_falconP` for `falconP 9 128`. -/
theorem theorem2_falcon512 (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap)
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 9 128 SK M Salt gen trap).advSUFlim A ≤
      ((falconP 9 128 SK M Salt gen trap).rU au ^ Cs * (rPcoset 9 128 gen trap ap ^ Cs *
          (falconP 9 128 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 9 128 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
        + binomCdf (falconP 9 128 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (rPcoset 9 128 gen trap ap ^ Cs *
            ((falconP 9 128 SK M Salt gen trap).advSPISIS Qs
              ((falconP 9 128 SK M Salt gen trap).redC A) +
              binomCdf (falconP 9 128 SK M Salt gen trap).pPreSmp Cs (Qs + 1))) ^ ((ap - 1) / ap)
        + binomCdf (falconP 9 128 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) (falconP 9 128 SK M Salt gen trap).pPreSmp Qs QH :=
  theorem2_falconP 9 128 gen trap falconEps_128_lt hL3 A Cs Qs QH hau hap hA

/-- **Theorem 2, Falcon⁺-1024.** `theorem2_falconP` for `falconP 10 256`. -/
theorem theorem2_falcon1024 (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap)
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconP 10 256 SK M Salt gen trap).advSUFlim A ≤
      ((falconP 10 256 SK M Salt gen trap).rU au ^ Cs * (rPcoset 10 256 gen trap ap ^ Cs *
          (falconP 10 256 SK M Salt gen trap).advISIS (QH + 1)
            ((falconP 10 256 SK M Salt gen trap).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
        + binomCdf (falconP 10 256 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (rPcoset 10 256 gen trap ap ^ Cs *
            ((falconP 10 256 SK M Salt gen trap).advSPISIS Qs
              ((falconP 10 256 SK M Salt gen trap).redC A) +
              binomCdf (falconP 10 256 SK M Salt gen trap).pPreSmp Cs (Qs + 1))) ^ ((ap - 1) / ap)
        + binomCdf (falconP 10 256 SK M Salt gen trap).pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) (falconP 10 256 SK M Salt gen trap).pPreSmp Qs QH :=
  theorem2_falconP 10 256 gen trap falconEps_256_lt hL3 A Cs Qs QH hau hap hA

/-! ### Corollaries 3–6 for Falcon⁺-512 and Falcon⁺-1024 -/

open Real

/-- **Corollary 3 for Falcon⁺-512.** `cor3` for `falconP 9 128`, with
`r_p = R_{a_p}(PreSmp ‖ D_{Λ(B)_{(c,0)},s})` (`rPcoset`, equal to `r_p` of the scheme by
`rP_eq_rPcoset`) and the bound of Corollary 1 (`falconP_cor1`) from Lemma 3 (`hL3`). -/
theorem cor3_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2)) + 120 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) 120 (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2))) ∧
      (72955 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 50) 120 (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) 120
            (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ≤ 72965 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(120 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (rPcoset 9 128 gen trap a).toReal ^ (2 ^ 64 + 2 ^ 50) *
          x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ := by
  rw [show rPcoset 9 128 gen trap = (falconP 9 128 SK Unit Unit gen trap).rP from
    funext fun a => (rP_eq_rPcoset (M := Unit) (Salt := Unit) 9 128 gen trap hL3 a).symm]
  exact (falconP 9 128 SK Unit Unit gen trap).cor3 falconEps_128_eq
    (fun a ha key hk c => falconP_cor1 9 128 gen trap falconEps_128_lt ha key
      (hL3 key hk).1 (hL3 key hk).2.1 (hL3 key hk).2.2 c)

/-- **Corollary 4 for Falcon⁺-512.** `cor4` for `falconP 9 128`, with
`r_u = R_{a_u}(U(R_q) ‖ U_h)` and the bound of Corollary 2 (`cor2_falcon`), with
`s ≥ η_ε(Λ_{h,q})` from Lemma 3 (`smoothNtru_of_lemma3`). -/
theorem cor4_falcon (gen : PMF (SK × Rq (2 ^ 9) 12289))
    (trap : SK → Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9) × Rz (2 ^ 9))
    (hL3 : TpdGenLemma3 9 gen trap) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2)) + (233 / 2) / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2))) ∧
      (7188 / 100 ≤ eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2)
          (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2)
            (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ≤ 7189 / 100) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(233 / 2 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ ((falconP 9 128 SK M Salt gen trap).rU a).toReal ^
          (2 ^ 64 + 2 ^ 50) * x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, -⟩ := eps_sq (ε := falconEps 128) 7 (by rw [falconEps_128_eq]; norm_num)
  have hε14 := falconEps_128_lt
  have hη := smoothNtru_of_lemma3 9 128 gen trap hL3 (by linarith)
  exact (falconP 9 128 SK M Salt gen trap).cor4 falconEps_128_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))

/-- **Corollary 5 for Falcon⁺-1024.** `cor5` for `falconP 10 256`, with
`r_p = R_{a_p}(PreSmp ‖ D_{Λ(B)_{(c,0)},s})` (`rPcoset`, equal to `r_p` of the scheme by
`rP_eq_rPcoset`) and the bound of Corollary 1 (`falconP_cor1`) from Lemma 3 (`hL3`). -/
theorem cor5_falcon (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2)) + 278 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 278 (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2))) ∧
      (157045 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 278
          (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 278
            (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ≤ 157055 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(278 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (rPcoset 10 256 gen trap a).toReal ^ (2 ^ 64 + 2 ^ 36) *
          x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ := by
  rw [show rPcoset 10 256 gen trap = (falconP 10 256 SK Unit Unit gen trap).rP from
    funext fun a => (rP_eq_rPcoset (M := Unit) (Salt := Unit) 10 256 gen trap hL3 a).symm]
  exact (falconP 10 256 SK Unit Unit gen trap).cor5 falconEps_256_eq
    (fun a ha key hk c => falconP_cor1 10 256 gen trap falconEps_256_lt ha key
      (hL3 key hk).1 (hL3 key hk).2.1 (hL3 key hk).2.2 c)

/-- **Corollary 6 for Falcon⁺-1024.** `cor6` for `falconP 10 256`, with
`r_u = R_{a_u}(U(R_q) ‖ U_h)` and the bound of Corollary 2 (`cor2_falcon`), with
`s ≥ η_ε(Λ_{h,q})` from Lemma 3 (`smoothNtru_of_lemma3`). -/
theorem cor6_falcon (gen : PMF (SK × Rq (2 ^ 10) 12289))
    (trap : SK → Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10) × Rz (2 ^ 10))
    (hL3 : TpdGenLemma3 10 gen trap) :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2)) + 274 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 274 (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2))) ∧
      (155915 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 274
          (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 274
            (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ≤ 155925 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(274 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ ((falconP 10 256 SK M Salt gen trap).rU a).toReal ^
          (2 ^ 64 + 2 ^ 36) * x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ := by
  obtain ⟨hε0, -⟩ := eps_sq (ε := falconEps 256) 8 (by rw [falconEps_256_eq]; norm_num)
  have hε14 := falconEps_256_lt
  have hη := smoothNtru_of_lemma3 10 256 gen trap hL3 (by linarith)
  exact (falconP 10 256 SK M Salt gen trap).cor6 falconEps_256_eq
    (fun a ha key hk => cor2_falcon _ _ key.2 (falconS_pos _ hε0) ha hε0 (by linarith)
      (hη key hk))

end Falcon
