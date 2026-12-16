import FalconProof.Params.Table3
import FalconProof.Falcon.Theorem2

/-!
# Section 5.4: strong unforgeability

Section 5.4 states that the bit security levels for the strong unforgeability of Falcon⁺-512 and
Falcon⁺-1024 are essentially those of Table 3, assuming that R-SPISIS is as hard as plain SIS.
Here the bound of Theorem 2 is evaluated as `table3_512_64`, `table3_512_58` and `table3_1024_64`
evaluate the bound of Theorem 1, as a success ratio for every running time `t ≥ Q_s + Q_H`:

* `sec54_suf_bound`: Theorem 2 with its terms bounded as in `table3_bound`. The terms of
  `Adv^{UF-CMA⋆}` (Remark 1) are those of Theorem 1 (`table3_main_star`); the R-SPISIS term is
  bounded by Claims 10 and 11 and by Lemma 11 applied to Claim 9 (`hop_le`); the Claim 7 term
  enters as a bound `t · S₇`.
* `claim7Term_le`: for `p_PreSmp,β ≥ p₀ > 0`, `Q_s ≥ 1` and `t ≥ Q_s + Q_H`, the Claim 7 term is
  at most `t · 2Q_s/(p₀²|Salt|)`.
* `sec54_suf_512_64` (113 bits), `sec54_suf_512_58` (118 bits; the paper states "essentially
  119") and `sec54_suf_1024_64` (254 bits; the paper states "essentially 256"), with the R-SPISIS
  assumption `Adv^{Q_s-R-SPISIS}(C) ≤ t · 2^-λ` at the SIS figure `λ` of Table 3 (120 and 278).
-/

open scoped ENNReal
open Real

noncomputable section

namespace Falcon

/-- The Claim 7 term as a success ratio: for `0 < p ≤ 1`, `Q_s ≥ 1` and `t ≥ Q_s + Q_H`,
`((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / K ≤ t · 2Q_s/(p²K)`. -/
lemma claim7_ratio_le {p Qs QH t K : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hQs : 1 ≤ Qs) (hQH : 0 ≤ QH)
    (ht : Qs + QH ≤ t) (hK : 0 < K) :
    ((Qs + 1) / (2 * p ^ 2) + 2 * QH / p) * Qs / K ≤ t * (2 * Qs / (p ^ 2 * K)) := by
  have h1 : (Qs + 1) / (2 * p ^ 2) ≤ Qs / p ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg p]
  have h2 : 2 * QH / p ≤ 2 * QH / p ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h3 : Qs / p ^ 2 + 2 * QH / p ^ 2 ≤ 2 * t / p ^ 2 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc ((Qs + 1) / (2 * p ^ 2) + 2 * QH / p) * Qs / K ≤ 2 * t / p ^ 2 * Qs / K := by
        gcongr; linarith
    _ = t * (2 * Qs / (p ^ 2 * K)) := by field_simp

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype C]
  [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
/-- **The Claim 7 term as a success ratio.** If `p₀ ≤ p_PreSmp,β` for some `p₀ > 0`, `Q_s ≥ 1`
and `t ≥ Q_s + Q_H`, then `((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / |Salt| ≤ t · 2Q_s/(p₀²|Salt|)`. -/
lemma claim7Term_le {p₀ t : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ S.pPreSmp.toReal) (Qs QH : ℕ)
    (hQs : 1 ≤ Qs) (ht : (Qs : ℝ) + QH ≤ t) :
    claim7Term (Salt := Salt) S.pPreSmp Qs QH ≤
      ENNReal.ofReal (t * (2 * Qs / (p₀ ^ 2 * Fintype.card Salt))) := by
  have hne : S.pPreSmp ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top S.pPreSmp_le_one
  have hp1 : S.pPreSmp.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top S.pPreSmp_le_one
  set p := S.pPreSmp.toReal with hpdef
  have hp0 : 0 < p := hp₀.trans_le hp
  have hK : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  have hQs' : (1 : ℝ) ≤ Qs := by exact_mod_cast hQs
  have e : claim7Term (Salt := Salt) S.pPreSmp Qs QH =
      ENNReal.ofReal (((Qs + 1) / (2 * p ^ 2) + 2 * QH / p) * Qs / Fintype.card Salt) := by
    rw [ENNReal.ofReal_div_of_pos hK, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_div_of_pos hp0, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hp0.le,
      ENNReal.ofReal_add (by positivity) (by norm_num), hpdef, ENNReal.ofReal_toReal hne]
    simp [claim7Term]
  rw [e]
  have ht0 : 0 ≤ t := by linarith [(Nat.cast_nonneg QH : (0 : ℝ) ≤ QH)]
  refine ENNReal.ofReal_le_ofReal
    ((claim7_ratio_le hp0 hp1 hQs' (Nat.cast_nonneg _) ht hK).trans ?_)
  gcongr

omit [DecidableEq T] in
/-- **The main term of Theorem 1 for `Adv^{UF-CMA⋆}` (Remark 1) with Lemma 11.** The proof of
`table3_main`, with Claim 6 for the event of Remark 1 (`claim6_star`). -/
theorem table3_main_star (A : Adversary PK M Salt C T) (Cs Qs QH L : ℕ) {t lam lam' ℓp ℓu : ℝ}
    (ht : 0 < t) (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign Qs QH tr)
    (hru : ∀ a, 1 < a → S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal)
    (hrp : ∀ a, 1 < a → S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal)
    (hISIS : S.advISIS (QH + 1) (S.redB A Cs L) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)))
    (hp : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rP a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam)) ^ ((a - 1) / a)) → -logb 2 (t * (2 : ℝ) ^ (-lam)) - ℓp ≤ -logb 2 p)
    (hlam : lam' ≤ lam - ℓp)
    (hu : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rU a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam')) ^ ((a - 1) / a)) →
        -logb 2 (t * (2 : ℝ) ^ (-lam')) - ℓu ≤ -logb 2 p) :
    (Thm1.game2 S A Cs L).toOuterMeasure {x | S.WinUFstar x ∧ St.Alive Cs x.2.2} ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu))) := by
  set F : Set (Outcome PK M Salt C T) := {x | S.WinUFstar x ∧ St.Alive Cs x.2.2}
  -- Claims 5 and 6
  have h4 : (Thm1.game4 S A Cs L).toOuterMeasure F ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)) := by
    rw [S.claim5 A Cs L F]; exact (S.claim6_star A Cs L Qs QH hA).trans hISIS
  -- Claim 4 at every order and the corollary for the preimage sampler
  have h3 : (Thm1.game3 S A Cs L).toOuterMeasure F ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam')) := by
    refine (hop_le Cs (by positivity) hrp (fun a ha => S.claim4 ha (hrp a ha).1 A Cs L F) h4
      hp).trans (ENNReal.ofReal_le_ofReal ?_)
    calc (2 : ℝ) ^ ℓp * (t * (2 : ℝ) ^ (-lam)) = t * (2 : ℝ) ^ (ℓp + -lam) := by
          rw [rpow_add two_pos]; ring
      _ ≤ t * (2 : ℝ) ^ (-lam') := mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) ht.le
  -- Claim 3 at every order and the corollary for uniformity
  refine (hop_le Cs (by positivity) hru (fun a ha => S.claim3 ha (hru a ha).1 A Cs L F) h3
    hu).trans_eq ?_
  rw [show -(lam' - ℓu) = ℓu + -lam' by ring, rpow_add two_pos]
  congr 1; ring

omit [DecidableEq T] in
/-- **The bound of Theorem 2 with the Rényi terms evaluated.** With the hypotheses of
`table3_bound`, an R-SPISIS advantage `≤ t · 2^-λ_S`, the
corollary `hs` for the preimage sampler at `x = t · 2^-λ_S + B` (Lemma 11 for
`E₂ = (G₃ ⇒ 1)` of Theorem 2, loss `ℓ_s`) and a bound `t · S₇` on the Claim 7 term,
`Adv^{SUF-CMA} ≤ t · 2^-(λ' - ℓ_u) + B + t · S' + (2^ℓ_s (t · 2^-λ_S + B) + B + t · S₇)`.
The proof is that of Theorem 2: the first hop and Remark 1, with the terms of Remark 1 as in
`table3_bound` (Claims 1 and 2, then `table3_main_star`), then Claims 7 and 8, Claim 9 with
Lemma 11 (`hop_le`), and Claims 10 and 11. -/
theorem sec54_suf_bound (A : Adversary PK M Salt C T) (Cs Qs QH : ℕ) {t lam lam' ℓp ℓu B
    S' lamS ℓs S7 : ℝ} (ht : 1 ≤ t)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign Qs QH tr)
    (hru : ∀ a, 1 < a → S.rU a ≠ ⊤ ∧ 1 ≤ (S.rU a).toReal)
    (hrp : ∀ a, 1 < a → S.rP a ≠ ⊤ ∧ 1 ≤ (S.rP a).toReal)
    (hbin : binomTerm S.pPreSmp.toReal Cs Qs ≤ B) (k : ℕ) (hSalt : Fintype.card Salt = 2 ^ k)
    (hsalt : (Cs : ℝ) * (Cs + QH) / 2 ^ (k : ℝ) / t ≤ S')
    (hISIS : S.advISIS (QH + 1) (S.redB A Cs (Cs + 1)) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lam)))
    (hp : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rP a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam)) ^ ((a - 1) / a)) → -logb 2 (t * (2 : ℝ) ^ (-lam)) - ℓp ≤ -logb 2 p)
    (hlam : lam' ≤ lam - ℓp)
    (hu : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rU a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lam')) ^ ((a - 1) / a)) →
        -logb 2 (t * (2 : ℝ) ^ (-lam')) - ℓu ≤ -logb 2 p)
    (hSPISIS : S.advSPISIS Qs (S.redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-lamS)))
    (hs : ∀ p : ℝ, 0 < p → (∀ a, 1 < a → p ≤ (S.rP a).toReal ^ Cs *
      (t * (2 : ℝ) ^ (-lamS) + B) ^ ((a - 1) / a)) →
        -logb 2 (t * (2 : ℝ) ^ (-lamS) + B) - ℓs ≤ -logb 2 p)
    (hS7 : 0 ≤ S7)
    (h7 : claim7Term (Salt := Salt) S.pPreSmp Qs QH ≤ ENNReal.ofReal (t * S7)) :
    S.advSUFlim A ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu)) + B + t * S' +
      ((2 : ℝ) ^ ℓs * (t * (2 : ℝ) ^ (-lamS) + B) + B + t * S7)) := by
  classical
  have hne : S.pPreSmp ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top S.pPreSmp_le_one
  have hp1 : S.pPreSmp.toReal ≤ 1 := (S.toReal_pPreSmp_mem (x := 0) (by simp)).2
  have hB0 : 0 ≤ B := by
    refine le_trans (Finset.sum_nonneg fun i _ => ?_) hbin
    have := ENNReal.toReal_nonneg (a := S.pPreSmp)
    have : 0 ≤ 1 - S.pPreSmp.toReal := by linarith
    positivity
  have ht0 : 0 < t := by linarith
  have hsalt2 : (Cs : ℝ) * (Cs + QH) / 2 ^ (k : ℝ) ≤ t * S' := by
    rw [div_div, div_le_iff₀ (by positivity)] at hsalt
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hS0 : 0 ≤ t * S' := le_trans (by positivity) hsalt2
  -- the binomial term
  have hbin' : binomCdf S.pPreSmp Cs (Qs + 1) ≤ ENNReal.ofReal B := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hne]
    rw [binomCdf_ofReal_succ ENNReal.toReal_nonneg hp1]
    exact ENNReal.ofReal_le_ofReal hbin
  -- the salt term
  have hsalt' : (Cs : ℝ≥0∞) * ((Cs + QH : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≤
      ENNReal.ofReal (t * S') := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by
        exact_mod_cast Fintype.card_pos)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hSalt]
    push_cast
    rw [← rpow_natCast]
    exact hsalt2
  refine Filter.limsup_le_of_le (h := (Filter.eventually_gt_atTop Cs).mono fun L hL => ?_)
  -- Remark 1: Claims 1 and 2, then Claims 3–6 with Lemma 11
  have h1 := (absDiff_le_iff.1 (S.claim1 A Cs L Qs QH hA S.WinUFstar)).1
  have h2 := (absDiff_le_iff.1 (S.claim2 A Cs L Qs QH hA S.WinUFstar)).1
  have hmain := S.table3_main_star A Cs Qs QH L ht0 hA hru hrp (S.redB_eq A Cs hL ▸ hISIS) hp
    hlam hu
  have hstar : S.advUFstar A L ≤
      (ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu))) + ENNReal.ofReal (t * S')) +
        ENNReal.ofReal B := h1.trans (add_le_add (h2.trans (add_le_add hmain hsalt')) hbin')
  -- Claims 10 and 11: `Pr[G₄] ≤ Adv^{SPISIS}(C) + p_binom ≤ t · 2^-λ_S + B`
  have h10 : (Thm2.game4 S A Cs L).toOuterMeasure {x | S.EvB x} ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-lamS) + B) := by
    rw [ENNReal.ofReal_add (by positivity) hB0]
    exact (S.claim10 A Cs L Qs hL).trans
      (add_le_add ((S.claim11 A L Qs QH hA).trans hSPISIS) hbin')
  -- Claim 9 at every order and the corollary for the preimage sampler
  have h9 := hop_le Cs (by positivity) hrp
    (fun a ha => S.claim9 ha (hrp a ha).1 A Cs L {x | S.EvB x}) h10 hs
  -- the first hop, then Claims 7 and 8
  calc S.advSUF A L
      ≤ (Thm2.game1 S A L).toOuterMeasure {x | Thm2.Win1 S x} + S.advUFstar A L :=
        (absDiff_le_iff.1 (S.thm2_hop1 A L)).1
    _ ≤ ((ENNReal.ofReal ((2 : ℝ) ^ ℓs * (t * (2 : ℝ) ^ (-lamS) + B)) + ENNReal.ofReal B) +
          ENNReal.ofReal (t * S7)) +
        ((ENNReal.ofReal (t * (2 : ℝ) ^ (-(lam' - ℓu))) + ENNReal.ofReal (t * S')) +
          ENNReal.ofReal B) := by
        refine add_le_add ?_ hstar
        calc _ ≤ (Thm2.game2 S A L).toOuterMeasure {x | S.EvB x} +
              claim7Term (Salt := Salt) S.pPreSmp Qs QH :=
                (absDiff_le_iff.1 (S.claim7_proof Qs QH A L hA)).1
          _ ≤ ((Thm2.game3 S A Cs L).toOuterMeasure {x | S.EvB x} +
                binomCdf S.pPreSmp Cs (Qs + 1)) +
                claim7Term (Salt := Salt) S.pPreSmp Qs QH :=
              add_le_add_left (absDiff_le_iff.1 (S.claim8 A Cs L Qs QH hL hA)).1 _
          _ ≤ _ := add_le_add (add_le_add h9 hbin') h7
    _ = _ := by
        have h2l : 0 ≤ (2 : ℝ) ^ ℓs * (t * (2 : ℝ) ^ (-lamS) + B) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (add_nonneg (by positivity) hB0) hS0,
          ENNReal.ofReal_add (by positivity) hB0,
          ENNReal.ofReal_add (add_nonneg h2l hB0) (by positivity),
          ENNReal.ofReal_add h2l hB0]
        ring

omit [DecidableEq T] in
/-- **Strong unforgeability of Falcon⁺-512 with `Q_s = 2^64`: 113 bits.** The assumptions of
`table3_512_64` (with the R-ISIS adversary `B` against `120` bits), and that of Theorem 2:
the R-SPISIS assumption for the adversary `C` of Figure 10,
`Adv^{Q_s-R-SPISIS}(C) ≤ t · 2^-120`. Section 5.4 assumes that R-SPISIS is as hard
as plain SIS, as it does for R-ISIS, and gives no separate figure; we use the SIS figure of
Table 3, 120 bits. The R-SPISIS term is bounded by Lemma 11 at the order of Corollary 3
(`a_p = 72.96`, loss at most 3.5 bits) at `x = t · 2^-120 + p_binom`, and the Claim 7 term by
`p_PreSmp,β ≥ 9/10` (Lemma 12) and `t ≥ Q_s + Q_H`: its success ratio is at most `2^-254`.
Then `Adv^{SUF-CMA}/t ≤ 2^-113`. -/
theorem sec54_suf_512_64 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : S.advSPISIS (2 ^ 64) (S.redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    S.advSUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 64 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (lemma12_binom512 hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 128) (by
    calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
      _ ≤ 2 ^ (4498 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) * (((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (2 : ℝ) ^ (-(254 : ℝ)) := by
    have e : ((2 ^ 64 + 2 ^ 50 : ℕ) : ℝ) = 2 ^ 64 + 2 ^ 50 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt_512 hQH ht
  -- the Claim 7 term, with `p_PreSmp,β ≥ 1 - 2^-14.31 ≥ 9/10`
  have hp9 : (9 / 10 : ℝ) ≤ S.pPreSmp.toReal := le_trans (by
    have : (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ 2 ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e4 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [rpow_neg two_pos.le]; norm_num
    linarith) hp
  have h7 := S.claim7Term_le (t := t) (by norm_num) hp9 (2 ^ 64) QH Nat.one_le_two_pow
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact ht)
  rw [hSalt] at h7
  obtain ⟨-, -, hru2⟩ := S.rU_mem (by norm_num) (hru (7173 / 100) (by norm_num))
  have hx : (2 : ℝ) ^ (-(120 : ℝ)) ≤ t * (2 : ℝ) ^ (-(120 : ℝ)) + (2 : ℝ) ^ (-(128 : ℝ)) := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ (-(120 : ℝ))) ht1
    have : (0 : ℝ) ≤ 2 ^ (-(128 : ℝ)) := by positivity
    linarith
  have h := S.sec54_suf_bound A (2 ^ 64 + 2 ^ 50) (2 ^ 64) QH ht1 hA
    (fun a ha => S.rU_fin hru ha) (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.cor3 hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (233 / 2 : ℝ) ≤ 120 - 35 / 10)
    (fun p hp hh => cor_bits (2 ^ 64 + 2 ^ 50) (fun a => (S.rU a).toReal)
      (fun a ha => (S.rU_fin hru ha).2) (by norm_num) hru2 (by norm_num)
      (le_mul_of_one_le_left (by positivity) ht1) hp hh (cor4_loss hε0.le hε71))
    hSPISIS ((S.cor3 hε hrp).2.2 _ hx) (by positivity) h7
  clear hbin hru hrp
  refine ratio_le h ?_
  -- the UF terms as in `table3_512_64`, the R-SPISIS term `2^3.5 (t 2^-120 + 2^-128)` and the
  -- Claim 7 term `t · 2^65/(0.81 · 2^320) ≤ t · 2^-254`
  have h04 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 85 / 100 := by
    rw [show (85 / 100 : ℝ) = 1 - 15 / 100 by norm_num, Real.rpow_le_iff_le_log two_pos
      (by norm_num)]
    have h := le_log_one_sub (y := 15 / 100) (by norm_num) (by norm_num) 6
    have h2 := Real.log_two_gt_d9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    nlinarith
  have e113 : (2 : ℝ) ^ (-(113 : ℝ)) = 1 / 2 ^ 113 := by rw [rpow_neg two_pos.le]; norm_num
  have e1 : (2 : ℝ) ^ (-(233 / 2 - 325 / 100 : ℝ)) ≤ 85 / 100 * (1 / 2 ^ 113) := by
    rw [show (-(233 / 2 - 325 / 100 : ℝ)) = -113 + -(1 / 4) by norm_num, rpow_add two_pos,
      show (-113 : ℝ) = -(113 : ℝ) by norm_num, e113, mul_comm]
    exact mul_le_mul_of_nonneg_right h04 (by positivity)
  have e16 : (2 : ℝ) ^ (35 / 10 : ℝ) ≤ 16 := by
    calc (2 : ℝ) ^ (35 / 10 : ℝ) ≤ 2 ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 16 := by norm_num
  have e120 : (2 : ℝ) ^ (-(120 : ℝ)) = 1 / 2 ^ 120 := by rw [rpow_neg two_pos.le]; norm_num
  have e128 : (2 : ℝ) ^ (-(128 : ℝ)) = 1 / 2 ^ 128 := by rw [rpow_neg two_pos.le]; norm_num
  have e254 : (2 : ℝ) ^ (-(254 : ℝ)) = 1 / 2 ^ 254 := by rw [rpow_neg two_pos.le]; norm_num
  have e7 : (2 * ((2 ^ 64 : ℕ) : ℝ) / ((9 / 10) ^ 2 * ((2 ^ 320 : ℕ) : ℝ))) ≤ 1 / 2 ^ 254 := by
    set_option exponentiation.threshold 320 in norm_num
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hR : (2 : ℝ) ^ (35 / 10 : ℝ) * (t * (1 / 2 ^ 120) + 1 / 2 ^ 128) ≤
      16 * (t * (1 / 2 ^ 120) + t * (1 / 2 ^ 128)) := by
    refine (mul_le_mul_of_nonneg_right e16 (by positivity)).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) ht1
  have key : (85 / 100 * (1 / 2 ^ 113) + 1 / 2 ^ 128 + 1 / 2 ^ 254 +
      (16 * (1 / 2 ^ 120 + 1 / 2 ^ 128) + 1 / 2 ^ 128 + 1 / 2 ^ 254) : ℝ) ≤ 1 / 2 ^ 113 := by
    norm_num
  rw [e120, e128, e254, e113] at *
  nlinarith [mul_le_mul_of_nonneg_left e1 ht0, mul_le_mul_of_nonneg_left key ht0,
    mul_le_mul_of_nonneg_left e7 ht0]

omit [DecidableEq T] in
/-- **Strong unforgeability of Falcon⁺-512 with `Q_s = 2^58`: 118 bits.** As
`sec54_suf_512_64`, with the assumptions of `table3_512_58`, `Q_s = 2^58`, `C_s = 2^58 + 2^44`,
the R-SPISIS assumption `Adv^{Q_s-R-SPISIS}(C) ≤ t · 2^-120`, and the order `a_p = 583.67` of
Table 3 for the R-SPISIS term (loss at most 0.5 bits). Then `Adv^{SUF-CMA}/t ≤ 2^-118`. The
paper states essentially 119 bits (introduction and Section 5.4; Table 1 lists 119); this bound
does not give 119 bits, since the
main terms of Theorems 1 and 2 are each close to `t · 2^-119`. -/
theorem sec54_suf_512_58 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t)
    (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 128 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 512)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : S.advSPISIS (2 ^ 58) (S.redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    S.advSUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(118 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 7 (by rw [hε]; norm_num)
  have hε71 : ε ^ 2 ≤ 1 / 2 ^ 71 := hε2.trans_le (by norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 58 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p512 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (table3_512_58_binom hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 128) (by
    calc (128 : ℝ) = 2 ^ (7 : ℝ) := by norm_num
      _ ≤ 2 ^ (3898 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) * (((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (2 : ℝ) ^ (-(260 : ℝ)) := by
    have e : ((2 ^ 58 + 2 ^ 44 : ℕ) : ℝ) = 2 ^ 58 + 2 ^ 44 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt (by norm_num) (by norm_num) (by norm_num) hQH ht
      (by rw [logb_four_mul]; norm_num)
  -- the Claim 7 term, with `p_PreSmp,β ≥ 1 - 2^-14.31 ≥ 9/10`
  have hp9 : (9 / 10 : ℝ) ≤ S.pPreSmp.toReal := le_trans (by
    have : (2 : ℝ) ^ (-(1431 / 100 : ℝ)) ≤ 2 ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e4 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [rpow_neg two_pos.le]; norm_num
    linarith) hp
  have h7 := S.claim7Term_le (t := t) (by norm_num) hp9 (2 ^ 58) QH Nat.one_le_two_pow
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact ht)
  rw [hSalt] at h7
  obtain ⟨-, -, hru2⟩ := S.rU_mem (by norm_num) (hru (58246 / 100) (by norm_num))
  have hx : (2 : ℝ) ^ (-(120 : ℝ)) ≤ t * (2 : ℝ) ^ (-(120 : ℝ)) + (2 : ℝ) ^ (-(128 : ℝ)) := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ (-(120 : ℝ))) ht1
    have : (0 : ℝ) ≤ 2 ^ (-(128 : ℝ)) := by positivity
    linarith
  have h := S.sec54_suf_bound A (2 ^ 58 + 2 ^ 44) (2 ^ 58) QH ht1 hA
    (fun a ha => S.rU_fin hru ha) (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.table3_512_58_bits_p hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (239 / 2 : ℝ) ≤ 120 - 1 / 2)
    (fun p hp hh => cor_bits (2 ^ 58 + 2 ^ 44) (fun a => (S.rU a).toReal)
      (fun a ha => (S.rU_fin hru ha).2) (by norm_num) hru2 (by norm_num)
      (le_mul_of_one_le_left (by positivity) ht1) hp hh (table3_512_58_loss_u hε0.le hε71))
    hSPISIS ((S.table3_512_58_bits_p hε hrp).2.2 _ hx) (by positivity) h7
  clear hbin hru hrp
  refine ratio_le h ?_
  -- the UF terms as in `table3_512_58`, the R-SPISIS term `2^0.5 (t 2^-120 + 2^-128)` and the
  -- Claim 7 term `t · 2^59/(0.81 · 2^320) ≤ t · 2^-260`
  have h08 : (2 : ℝ) ^ (-(8 / 100 : ℝ)) ≤ 95 / 100 := by
    rw [show (95 / 100 : ℝ) = 1 - 5 / 100 by norm_num, Real.rpow_le_iff_le_log two_pos
      (by norm_num)]
    have h := le_log_one_sub (y := 5 / 100) (by norm_num) (by norm_num) 4
    have h2 := Real.log_two_gt_d9
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h ⊢
    nlinarith
  have e119 : (2 : ℝ) ^ (-(119 : ℝ)) = 1 / 2 ^ 119 := by rw [rpow_neg two_pos.le]; norm_num
  have e1 : (2 : ℝ) ^ (-(239 / 2 - 42 / 100 : ℝ)) ≤ 95 / 100 * (1 / 2 ^ 119) := by
    rw [show (-(239 / 2 - 42 / 100 : ℝ)) = -119 + -(8 / 100) by norm_num, rpow_add two_pos,
      show (-119 : ℝ) = -(119 : ℝ) by norm_num, e119, mul_comm]
    exact mul_le_mul_of_nonneg_right h08 (by positivity)
  have e2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by norm_num
  have e118 : (2 : ℝ) ^ (-(118 : ℝ)) = 1 / 2 ^ 118 := by rw [rpow_neg two_pos.le]; norm_num
  have e120 : (2 : ℝ) ^ (-(120 : ℝ)) = 1 / 2 ^ 120 := by rw [rpow_neg two_pos.le]; norm_num
  have e128 : (2 : ℝ) ^ (-(128 : ℝ)) = 1 / 2 ^ 128 := by rw [rpow_neg two_pos.le]; norm_num
  have e260 : (2 : ℝ) ^ (-(260 : ℝ)) = 1 / 2 ^ 260 := by rw [rpow_neg two_pos.le]; norm_num
  have e7 : (2 * ((2 ^ 58 : ℕ) : ℝ) / ((9 / 10) ^ 2 * ((2 ^ 320 : ℕ) : ℝ))) ≤ 1 / 2 ^ 260 := by
    set_option exponentiation.threshold 320 in norm_num
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hR : (2 : ℝ) ^ (1 / 2 : ℝ) * (t * (1 / 2 ^ 120) + 1 / 2 ^ 128) ≤
      2 * (t * (1 / 2 ^ 120) + t * (1 / 2 ^ 128)) := by
    refine (mul_le_mul_of_nonneg_right e2 (by positivity)).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) ht1
  have key : (95 / 100 * (1 / 2 ^ 119) + 1 / 2 ^ 128 + 1 / 2 ^ 260 +
      (2 * (1 / 2 ^ 120 + 1 / 2 ^ 128) + 1 / 2 ^ 128 + 1 / 2 ^ 260) : ℝ) ≤ 1 / 2 ^ 118 := by
    set_option exponentiation.threshold 320 in norm_num
  rw [e118, e120, e128, e260] at *
  have k1 := mul_le_mul_of_nonneg_left e1 ht0
  have k2 := mul_le_mul_of_nonneg_left key ht0
  have k3 := mul_le_mul_of_nonneg_left e7 ht0
  set_option exponentiation.threshold 320 in nlinarith

omit [DecidableEq T] in
/-- **Strong unforgeability of Falcon⁺-1024 with `Q_s = 2^64`: 254 bits.** As
`sec54_suf_512_64`, with the assumptions of `table3_1024_64`, the R-SPISIS assumption
`Adv^{Q_s-R-SPISIS}(C) ≤ t · 2^-278` (the SIS figure of Table 3, as for R-ISIS), and the order
`a_p = 157.05` of Corollary 5 for the R-SPISIS term (loss at most 4 bits). The salt term of
Theorem 1 has success ratio at most `(1 + 2^-28)² · 2^-256` (`sec54_salt_1024`) and the Claim 7
term at most `2^65/(0.81 · 2^320) ≤ 2.5 · 2^-256`, with `p_PreSmp,β ≥ 9/10` (Lemma 12). Then
`Adv^{SUF-CMA}/t ≤ 2^-254`. The paper states "essentially 256 bits"; the Claim 7 term alone has
success ratio above `2^-256`. -/
theorem sec54_suf_1024_64 (A : Adversary PK M Salt C T) (QH : ℕ) {t : ℝ}
    (ht : 2 ^ 64 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    {ε : ℝ} (hε : ε = (2 ^ 64 * 256 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hru : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → prenyi a (PMF.uniformOfFintype C)
      (S.gauss.map (S.f k.2)) ≤ ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hrp : ∀ a : ℝ, 2 ≤ a → ∀ k, S.gen k ≠ 0 → ∀ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2))
    (hP : ∀ k, S.gen k ≠ 0 → ∀ c, PRelErrLe (S.preSmp k.1 c) (S.dLat k.2 c) (2 * ε / (1 - ε)))
    (ρL ρLt K : SK × PK → C → ℝ) (hK : ∀ k, S.gen k ≠ 0 → ∀ c, 0 < K k c)
    (hL2 : ∀ k, S.gen k ≠ 0 → ∀ c, (S.dLat k.2 c).toOuterMeasure {v | S.short v = false} ≤
      ENNReal.ofReal (ρL k c / ρLt k c *
        (√(exp (1 - (11 / 10 : ℝ) ^ 2) * (11 / 10) ^ 2)) ^ (2 * 1024)))
    (hL5 : ∀ k, S.gen k ≠ 0 → ∀ c, (1 - ε) * K k c ≤ ρL k c ∧ ρL k c ≤ (1 + ε) * K k c ∧
      (1 - ε) * K k c ≤ ρLt k c ∧ ρLt k c ≤ (1 + ε) * K k c)
    (hISIS : S.advISIS (QH + 1) (S.redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
      ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ))))
    (hSPISIS : S.advSPISIS (2 ^ 64) (S.redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    S.advSUFlim A / ENNReal.ofReal t ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(254 : ℝ))) := by
  obtain ⟨hε0, hε2⟩ := eps_sq (ε := ε) 8 (by rw [hε]; norm_num)
  have hQH : (0 : ℝ) ≤ QH := Nat.cast_nonneg _
  have ht1 : 1 ≤ t := by linarith [show (1 : ℝ) ≤ 2 ^ 64 by norm_num]
  obtain ⟨hp, hp1⟩ := S.toReal_pPreSmp_mem (S.lemma12_p1024 hε hP ρL ρLt K hK hL2 hL5)
  have hbin := (lemma12_binom1024 hp hp1).trans (two_rpow_neg_two_rpow_le (lam := 300) (by
    calc (300 : ℝ) ≤ 2 ^ (9 : ℝ) := by norm_num
      _ ≤ 2 ^ (3289 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)))
  have hsalt : ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) * (((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) + QH) /
      2 ^ ((320 : ℕ) : ℝ) / t ≤ (1 + 2 ^ (-(28 : ℝ))) ^ 2 * (2 : ℝ) ^ (-(256 : ℝ)) := by
    have e : ((2 ^ 64 + 2 ^ 36 : ℕ) : ℝ) = 2 ^ 64 + 2 ^ 36 := by norm_num
    rw [e, Nat.cast_ofNat]
    exact sec54_salt_1024 hQH ht
  -- the Claim 7 term, with `p_PreSmp,β ≥ 1 - 2^-28.62 ≥ 9/10`
  have hp9 : (9 / 10 : ℝ) ≤ S.pPreSmp.toReal := le_trans (by
    have : (2 : ℝ) ^ (-(2862 / 100 : ℝ)) ≤ 2 ^ (-(4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e4 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by rw [rpow_neg two_pos.le]; norm_num
    linarith) hp
  have h7 := S.claim7Term_le (t := t) (by norm_num) hp9 (2 ^ 64) QH Nat.one_le_two_pow
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; exact ht)
  rw [hSalt] at h7
  have hx : (2 : ℝ) ^ (-(278 : ℝ)) ≤ t * (2 : ℝ) ^ (-(278 : ℝ)) + (2 : ℝ) ^ (-(300 : ℝ)) := by
    have := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ 2 ^ (-(278 : ℝ))) ht1
    have : (0 : ℝ) ≤ 2 ^ (-(300 : ℝ)) := by positivity
    linarith
  have h := S.sec54_suf_bound A (2 ^ 64 + 2 ^ 36) (2 ^ 64) QH ht1 hA
    (fun a ha => S.rU_fin hru ha) (fun a ha => S.rP_fin hrp ha) hbin 320 hSalt hsalt hISIS
    ((S.cor5 hε hrp).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    (by norm_num : (274 : ℝ) ≤ 278 - 4)
    ((S.cor6 hε hru).2.2 _ (le_mul_of_one_le_left (by positivity) ht1))
    hSPISIS ((S.cor5 hε hrp).2.2 _ hx) (by positivity) h7
  clear hbin hru hrp
  refine ratio_le h ?_
  -- in units of `2^-256`: `2^-14 + 2^-44 + (1 + 2^-28)² + 16 (2^-22 + 2^-44) + 2^-44 + 2.5 ≤ 4`
  have e16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  have e256 : (2 : ℝ) ^ (-(256 : ℝ)) = 1 / 2 ^ 256 := by rw [rpow_neg two_pos.le]; norm_num
  have e254 : (2 : ℝ) ^ (-(254 : ℝ)) = 1 / 2 ^ 256 * 4 := by
    rw [rpow_neg two_pos.le]; norm_num
  have e270 : (2 : ℝ) ^ (-(274 - 4 : ℝ)) = 1 / 2 ^ 256 * (1 / 2 ^ 14) := by
    rw [show (-(274 - 4 : ℝ)) = -(256 : ℝ) + -(14 : ℝ) by norm_num, rpow_add two_pos, e256,
      rpow_neg two_pos.le]
    norm_num
  have e278 : (2 : ℝ) ^ (-(278 : ℝ)) = 1 / 2 ^ 256 * (1 / 2 ^ 22) := by
    rw [show (-(278 : ℝ)) = -(256 : ℝ) + -(22 : ℝ) by norm_num, rpow_add two_pos, e256,
      rpow_neg two_pos.le]
    norm_num
  have e300 : (2 : ℝ) ^ (-(300 : ℝ)) ≤ t * (1 / 2 ^ 256 * (1 / 2 ^ 44)) := by
    rw [show (-(300 : ℝ)) = -(256 : ℝ) + -(44 : ℝ) by norm_num, rpow_add two_pos, e256,
      show (2 : ℝ) ^ (-(44 : ℝ)) = 1 / 2 ^ 44 by rw [rpow_neg two_pos.le]; norm_num]
    exact le_mul_of_one_le_left (by positivity) ht1
  have e28 : (2 : ℝ) ^ (-(28 : ℝ)) = 1 / 2 ^ 28 := by rw [rpow_neg two_pos.le]; norm_num
  have e7 : (2 * ((2 ^ 64 : ℕ) : ℝ) / ((9 / 10) ^ 2 * ((2 ^ 320 : ℕ) : ℝ))) ≤
      1 / 2 ^ 256 * (5 / 2) := by
    set_option exponentiation.threshold 320 in norm_num
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have ht256 : (0 : ℝ) ≤ t * (1 / 2 ^ 256) := mul_nonneg ht0 (by positivity)
  have key : (1 / 2 ^ 14 + 1 / 2 ^ 44 + (1 + 1 / 2 ^ 28) ^ 2 +
      (16 * (1 / 2 ^ 22 + 1 / 2 ^ 44) + 1 / 2 ^ 44 + 5 / 2) : ℝ) ≤ 4 := by norm_num
  rw [e16, e254, e270, e278, e28, e256]
  nlinarith [mul_le_mul_of_nonneg_left key ht256, mul_le_mul_of_nonneg_left e7 ht0]

end Scheme

end Falcon
