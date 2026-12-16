import FalconProof.Params.Binom
import FalconProof.Params.RenyiLoss
import FalconProof.Renyi.RelErr
import FalconProof.Falcon.Theorem1

/-!
# Lemma 12 (optimal `C_s`)

`pPreSmp` (`Falcon/Scheme.lean`) is
`p_PreSmp,β = min_{(B,·) ∈ TpdGen, c ∈ R_q} Pr_{PreSmp(B, s, (c, 0))}[‖(s₁, s₂)‖₂ ≤ β]`.
The proof of Lemma 12 first bounds it:

* `lemma12_short_ge` (Lemmas 7 and 10):
  `Pr_{PreSmp}[‖s‖₂ ≤ β] ≥ 1 - Pr_{D_{Λ_c}}[‖s‖₂ > β] · (1 + 2ε/(1-ε))`;
* `lemma12_tail` (Lemma 2 with `β = τ s √(2n)`, Lemma 5 and `det(Λ) = det(Λ + t)`):
  `Pr_{D_{Λ_c}}[‖s‖₂ > β] ≤ (1+ε)/(1-ε) · (√(e^{1-τ²} τ²))^{2n}`;
* `lemma12_pPreSmp_ge`: hence
  `p_PreSmp,β ≥ 1 - (1+ε)/(1-ε) · (√(e^{1-τ²} τ²))^{2n} · (1 + 2ε/(1-ε))`;
* `lemma12_p512`, `lemma12_p1024`: with `ε = (2^64 · 128)^{-1/2}` (resp. `(2^64 · 256)^{-1/2}`),
  `τ = 1.1` and `n = 512` (resp. `1024`), `p_PreSmp,β ≥ 1 - 2^-14.31` (resp. `1 - 2^-28.62`).

Then condition (3), equation (4) and the values `2^{-2^{44.98}}`, `2^{-2^{32.89}}`
(`Params/Binom.lean`) give **Lemma 12** (`lemma12_512`, `lemma12_1024`), and the same steps
give `C_s = 2^58 + 2^44` for Table 3's column `Q_s = 2^58` (`lemma12_512_58`).

Lemmas 2 and 5 are about the lattice `Λ(B)`, which the abstract scheme does not have. They enter
as hypotheses in the paper's form, with real numbers `ρ_s(Λ)`, `ρ_s(Λ + t)` and
`K = (√(2π) s)^{2n}/det(Λ)` for each key and syndrome. `Cited/LatticeGauss.lean` proves both
lemmas (`lemma2`, `lemma5`) for full-rank lattices in `ℝ^ι`.
-/

open scoped ENNReal
open Real Finset

namespace Falcon

/-- Rational upper bound for `τ² e^{1-τ²}`. -/
def tailHi : ℚ := 121 / 100 * (8105842460247 / 10000000000000)

lemma tailBase_le : tailBase ≤ (tailHi : ℝ) := by
  unfold tailBase tailHi
  push_cast
  exact mul_le_mul_of_nonneg_left exp_neg_021_le (by norm_num)

/-- `log(τ² e^{1-τ²}) ≤ -0.0193796371…` -/
lemma log_tailBase_le :
    log tailBase ≤ -(∑ i ∈ range 4, (1 - (tailHi : ℝ)) ^ (i + 1) / (i + 1)) +
      (1 - (tailHi : ℝ)) ^ (4 + 1) / (tailHi : ℝ) := by
  have h1 : log tailBase ≤ log (tailHi : ℝ) := Real.log_le_log tailBase_pos tailBase_le
  have h2 := log_one_sub_le (y := 1 - (tailHi : ℝ)) (by unfold tailHi; norm_num)
    (by unfold tailHi; norm_num) 4
  rw [sub_sub_cancel] at h2
  exact h1.trans h2

/-- The bound of the proof of Lemma 12,
`T_n(ε) = (1+ε)/(1-ε) · (τ² e^{1-τ²})^n · (1 + 2ε/(1-ε))` for `τ = 1.1`. -/
noncomputable def tailT (n : ℕ) (ε : ℝ) : ℝ :=
  (1 + ε) / (1 - ε) * tailBase ^ n * (1 + 2 * ε / (1 - ε))

lemma log_tailT_le {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    log (tailT n ε) ≤ 3 * ε + n * log tailBase + 3 * ε := by
  have h1e : 0 < 1 - ε := by linarith
  have hq : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) h1e
  have hp : 0 < tailBase ^ n := pow_pos tailBase_pos n
  unfold tailT
  set δ := 2 * ε / (1 - ε)
  have hδ : 0 ≤ δ := div_nonneg (by linarith) h1e.le
  have hδε : δ ≤ 3 * ε := by
    rw [div_le_iff₀ h1e]; nlinarith
  rw [Real.log_mul (mul_pos hq hp).ne' (by linarith : 0 < 1 + δ).ne', Real.log_mul hq.ne' hp.ne',
    Real.log_pow]
  have ha : log ((1 + ε) / (1 - ε)) ≤ 3 * ε := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one h1e.ne', div_le_iff₀ h1e]
    nlinarith
  have hb : log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith); linarith
  linarith

/-- Proof of Lemma 12, Falcon⁺-512: `T_{512}(ε) ≤ 2^-14.31` for `0 ≤ ε ≤ 2^-35`. -/
theorem tail512_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 35) :
    tailT 512 ε ≤ (2 : ℝ) ^ (-(1431 / 100 : ℝ)) := by
  have hsmall : (1 : ℝ) / 2 ^ 35 ≤ 1 / 3 := by norm_num
  have hε3 : ε ≤ 1 / 3 := hε'.trans hsmall
  have hT : 0 < tailT 512 ε := by
    unfold tailT
    have := tailBase_pos
    have h1e : 0 < 1 - ε := by linarith
    have : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) h1e
    have : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) h1e.le
    positivity
  rw [le_two_rpow_iff hT]
  have h := log_tailT_le (n := 512) hε hε3
  have hl := log_tailBase_le
  have h2 := Real.log_two_lt_d9
  simp only [sum_range_succ, sum_range_zero, tailHi] at hl
  push_cast at h hl
  norm_num at hl
  nlinarith

/-- Proof of Lemma 12, Falcon⁺-1024: `T_{1024}(ε) ≤ 2^-28.62` for `0 ≤ ε ≤ 2^-35`. -/
theorem tail1024_le {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2 ^ 35) :
    tailT 1024 ε ≤ (2 : ℝ) ^ (-(2862 / 100 : ℝ)) := by
  have hsmall : (1 : ℝ) / 2 ^ 35 ≤ 1 / 3 := by norm_num
  have hε3 : ε ≤ 1 / 3 := hε'.trans hsmall
  have hT : 0 < tailT 1024 ε := by
    unfold tailT
    have := tailBase_pos
    have h1e : 0 < 1 - ε := by linarith
    have : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) h1e
    have : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) h1e.le
    positivity
  rw [le_two_rpow_iff hT]
  have h := log_tailT_le (n := 1024) hε hε3
  have hl := log_tailBase_le
  have h2 := Real.log_two_lt_d9
  simp only [sum_range_succ, sum_range_zero, tailHi] at hl
  push_cast at h hl
  norm_num at hl
  nlinarith

/-- `(√(e^{1-τ²} τ²))^{2n} = (τ² e^{1-τ²})^n`, which is `tailBase^n` for `τ = 1.1`. -/
lemma tailBase_pow (n : ℕ) :
    (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * n) = tailBase ^ n := by
  rw [pow_mul, sq_sqrt (by positivity), tailBase]
  norm_num
  ring_nf

/-! ### `p_PreSmp,β` and the first part of the proof of Lemma 12 -/

/-- `Pr_P[‖v‖₂ ≤ β] ≥ 1 - T` from `Pr_P[‖v‖₂ > β] ≤ T`. -/
lemma short_ge_of_tail {V : Type} (P : PMF V) (short : V → Bool) {T : ℝ} (hT0 : 0 ≤ T)
    (hT : P.toOuterMeasure {v | short v = false} ≤ ENNReal.ofReal T) :
    ENNReal.ofReal (1 - T) ≤ P.toOuterMeasure {v | short v = true} := by
  have hsum : P.toOuterMeasure {v | short v = true} +
      P.toOuterMeasure {v | short v = false} = 1 := by
    have h := PMF.toOuterMeasure_add_compl P {v | short v = true}
    have hc : {v | short v = true}ᶜ = {v | short v = false} := by
      ext v; simp
    rwa [hc] at h
  have hne : P.toOuterMeasure {v | short v = false} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ le_add_self)
  calc ENNReal.ofReal (1 - T) = ENNReal.ofReal 1 - ENNReal.ofReal T := ENNReal.ofReal_sub _ hT0
    _ ≤ 1 - P.toOuterMeasure {v | short v = false} := by
        rw [ENNReal.ofReal_one]; exact tsub_le_tsub_left hT 1
    _ = P.toOuterMeasure {v | short v = true} := by
        rw [← hsum, ENNReal.add_sub_cancel_right hne]

section Scheme

variable {SK PK M Salt C V T : Type}

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- **Proof of Lemma 12, Lemmas 7 and 10.** If `δ_RE(PreSmp, D_{Λ_c}) ≤ 2ε/(1-ε)` (Lemma 7),
which for `ε < 1/4` gives `sup(PreSmp) = sup(D_{Λ_c})`, and `Pr_{D_{Λ_c}}[‖s‖₂ > β] ≤ T`, then by
Lemma 10 `Pr_{PreSmp}[‖s‖₂ ≤ β] ≥ 1 - T · (1 + 2ε/(1-ε))`. -/
theorem lemma12_short_ge {ε T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4) (hT0 : 0 ≤ T) (k : SK × PK)
    (c : C) (hP : PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (hT : (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤ ENNReal.ofReal T) :
    ENNReal.ofReal (1 - T * (1 + 2 * ε / (1 - ε))) ≤
      (S.preSmp k.1 c).toOuterMeasure {v | S.short v = true} := by
  have hδ : 0 ≤ 2 * ε / (1 - ε) := div_nonneg (by linarith) (by linarith)
  refine short_ge_of_tail _ _ (mul_nonneg hT0 (by linarith)) ?_
  have hsup := support_eq_of_PRelErrLe hP (by rw [div_lt_one (by linarith)]; linarith)
  refine (lemma10 _ _ hsup rfl S.short).trans ?_
  rw [ENNReal.ofReal_mul hT0, ENNReal.ofReal_add zero_le_one hδ, ENNReal.ofReal_one]
  gcongr
  exact pRelErr_le_of_PRelErrLe hP

/-- **Proof of Lemma 12, Lemmas 2 and 5.** Lemma 2 for `D_{Λ_c}` with `β = τ s √(2n)` gives
`Pr_{D_{Λ_c}}[‖s‖₂ > β] ≤ ρ_s(Λ)/ρ_s(Λ + t) · (√(e^{1-τ²} τ²))^{2n}`; Lemma 5 for `Λ` and for
`Λ + t`, with `det(Λ) = det(Λ + t)` (the same `K = (√(2π) s)^{2n}/det(Λ)` for both), gives
`ρ_s(Λ)/ρ_s(Λ + t) ≤ (1+ε)/(1-ε)`. -/
theorem lemma12_tail (n : ℕ) {ε τ ρL ρLt K : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (k : SK × PK) (c : C)
    (hK : 0 < K)
    (hL2 : (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL / ρLt * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ (2 * n)))
    (hL5 : (1 - ε) * K ≤ ρL ∧ ρL ≤ (1 + ε) * K ∧ (1 - ε) * K ≤ ρLt ∧ ρLt ≤ (1 + ε) * K) :
    (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal ((1 + ε) / (1 - ε) * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ (2 * n)) := by
  refine hL2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  obtain ⟨-, h2, h3, -⟩ := hL5
  have h1e : 0 < 1 - ε := by linarith
  calc ρL / ρLt ≤ (1 + ε) * K / ((1 - ε) * K) :=
        div_le_div₀ (by positivity) h2 (by positivity) h3
    _ = (1 + ε) / (1 - ε) := mul_div_mul_right _ _ hK.ne'

/-- **Proof of Lemma 12, the bound on `p_PreSmp,β`.** With Lemma 7 (`hP`), Lemma 2 (`hL2`) and
Lemma 5 (`hL5`) for every key in the support of `TpdGen` and every syndrome `c`,
`p_PreSmp,β ≥ 1 - (1+ε)/(1-ε) · (√(e^{1-τ²} τ²))^{2n} · (1 + 2ε/(1-ε))`. -/
theorem lemma12_pPreSmp_ge (n : ℕ) {ε τ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 4)
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ (2 * n)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    ENNReal.ofReal (1 - (1 + ε) / (1 - ε) * (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ (2 * n) *
      (1 + 2 * ε / (1 - ε))) ≤ S.pPreSmp :=
  S.le_pPreSmp fun k hk c => S.lemma12_short_ge hε0 hε1
    (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)) k c (hP k hk c)
    (S.lemma12_tail n hε0 (by linarith) k c (hK k hk c) (hL2 k hk c) (hL5 k hk c))

/-- **Proof of Lemma 12, Falcon⁺-512: `p_PreSmp,β ≥ 1 - 2^-14.31`**, with
`ε = (2^64 · 128)^{-1/2}`, `τ = 1.1` and `n = 512`. -/
theorem lemma12_p512 {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    ENNReal.ofReal (1 - (2 : ℝ) ^ (-(1431 / 100 : ℝ))) ≤ S.pPreSmp := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε35 : ε ≤ 1 / 2 ^ 35 := by
    nlinarith [show (1 : ℝ) / 2 ^ (64 + 7) ≤ (1 / 2 ^ 35) ^ 2 by norm_num]
  have h := S.lemma12_pPreSmp_ge 512 hε0.le
    (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 / 4 by norm_num])
    hP ρL ρLt K hK hL2 hL5
  rw [tailBase_pow] at h
  have ht := tail512_le hε0.le hε35
  unfold tailT at ht
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h

/-- **Proof of Lemma 12, Falcon⁺-1024: `p_PreSmp,β ≥ 1 - 2^-28.62`**, with
`ε = (2^64 · 256)^{-1/2}`, `τ = 1.1` and `n = 1024`. -/
theorem lemma12_p1024 {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 1024)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    ENNReal.ofReal (1 - (2 : ℝ) ^ (-(2862 / 100 : ℝ))) ≤ S.pPreSmp := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hε35 : ε ≤ 1 / 2 ^ 35 := by
    nlinarith [show (1 : ℝ) / 2 ^ (64 + 8) ≤ (1 / 2 ^ 35) ^ 2 by norm_num]
  have h := S.lemma12_pPreSmp_ge 1024 hε0.le
    (by linarith [show (1 : ℝ) / 2 ^ 35 < 1 / 4 by norm_num]) hP ρL ρLt K hK hL2 hL5
  rw [tailBase_pow] at h
  have ht := tail1024_le hε0.le hε35
  unfold tailT at ht
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans h

/-- `1 - 2^-14.31 ≤ p_PreSmp,β` and `p_PreSmp,β ≤ 1` for the real number `p_PreSmp,β`. -/
lemma toReal_pPreSmp_mem [Nonempty C] {x : ℝ} (hx : ENNReal.ofReal x ≤ S.pPreSmp) :
    x ≤ S.pPreSmp.toReal ∧ S.pPreSmp.toReal ≤ 1 := by
  have h1 := S.pPreSmp_le_one
  have hne : S.pPreSmp ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  refine ⟨?_, ?_⟩
  · by_cases hx0 : 0 ≤ x
    · exact (ENNReal.ofReal_le_iff_le_toReal hne).1 hx
    · exact (lt_of_not_ge hx0).le.trans ENNReal.toReal_nonneg
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1

/-- **Lemma 12 (optimal `C_s`), Falcon⁺-512.** For `λ = 128` and `Q_s = 2^64`,
`argmin_{C_s} {C_s | ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ 2^-λ} ≤ 2^64 + 2^50` for
`p = p_PreSmp,β`,
under the hypotheses of its proof (Lemmas 7, 2 and 5 with `ε = (2^64 · 128)^{-1/2}`,
`τ = 1.1`, `n = 512`). -/
theorem lemma12_512 [Nonempty C] {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    sInf {Cs : ℕ | binomTerm S.pPreSmp.toReal Cs (2 ^ 64) ≤ (2 : ℝ) ^ (-(128 : ℝ))} ≤
      2 ^ 64 + 2 ^ 50 := by
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  refine Nat.sInf_le ((lemma12_binom512 hp hp1).trans (two_rpow_neg_two_rpow_le ?_))
  calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
    _ ≤ 2 ^ (4498 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Lemma 12 (optimal `C_s`), Falcon⁺-1024.** For `λ = 256` and `Q_s = 2^64`,
`argmin_{C_s} {C_s | ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ 2^-λ} ≤ 2^64 + 2^36` for
`p = p_PreSmp,β`,
under the hypotheses of its proof (Lemmas 7, 2 and 5 with `ε = (2^64 · 256)^{-1/2}`,
`τ = 1.1`, `n = 1024`). -/
theorem lemma12_1024 [Nonempty C] {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 1024)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    sInf {Cs : ℕ | binomTerm S.pPreSmp.toReal Cs (2 ^ 64) ≤ (2 : ℝ) ^ (-(256 : ℝ))} ≤
      2 ^ 64 + 2 ^ 36 := by
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p1024 hε hP ρL ρLt K hK hL2 hL5)
  refine Nat.sInf_le ((lemma12_binom1024 hp hp1).trans (two_rpow_neg_two_rpow_le ?_))
  calc (256 : ℝ) = 2 ^ (8 : ℝ) := by norm_num
    _ ≤ 2 ^ (3289 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- **Lemma 12 for Table 3's column `Q_s = 2^58`, Falcon⁺-512.** For `λ = 128` and `Q_s = 2^58`,
`argmin_{C_s} {C_s | ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} p^i ≤ 2^-λ} ≤ 2^58 + 2^44` for
`p = p_PreSmp,β`, under the hypotheses of `lemma12_512`. -/
theorem lemma12_512_58 [Nonempty C] {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c) :
    sInf {Cs : ℕ | binomTerm S.pPreSmp.toReal Cs (2 ^ 58) ≤ (2 : ℝ) ^ (-(128 : ℝ))} ≤
      2 ^ 58 + 2 ^ 44 := by
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  refine Nat.sInf_le ((table3_512_58_binom hp hp1).trans (two_rpow_neg_two_rpow_le ?_))
  calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
    _ ≤ 2 ^ (3898 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

end Scheme

end Scheme

end Falcon
