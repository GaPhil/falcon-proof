import FalconProof.Falcon.Claim7

/-!
# Theorem 2 (strong unforgeability of CoreFalcon⁺)

For every adversary making at most `Q_s` signing and `Q_H` random-oracle queries, every `C_s`,
`a_u, a_p > 1` and every cap `L > C_s` on the signing loop:

`Adv^{SUF-CMA} ≤ [right-hand side of Theorem 1]`
`            + (r_p^{C_s} · (Adv^{Q_s-R-SPISIS}(C) + p_binom))^{(a_p-1)/a_p} + p_binom`
`            + ((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / |Salt|`,

with `r_u`, `r_p` and `p = p_PreSmp,β` as in Theorem 1.

The proof follows the paper's sequence of games `G₀` (`ufcma`), `Thm2.game1`, …, `Thm2.game5`:
the first hop to `G₁` (`thm2_hop1`, with Remark 1 for `Adv^{UF-CMA⋆}`), Claim 7 (`G₁ → G₂`,
[BBD+23, Thm. 3], `claim7_proof`), Claim 8 (`G₂ → G₃`,
`claim8`), Claim 9 (`G₃ → G₄`, `claim9`), Claim 10 (`G₄ → G₅`, `claim10`) and Claim 11
(`G₅ → Q_s-R-SPISIS`, `claim11`). The paper's signing loop has no cap; with `L > C_s` the cap is
reached only after the budget is exceeded. Running times are not modelled.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq T] in
/-- **Theorem 2 (strong unforgeability of CoreFalcon⁺), signing loop capped at `L > C_s`.**
`p = p_PreSmp,β`; the maxima `r_u`, `r_p` are assumed finite (`hru`, `hrp`). -/
theorem theorem2_cap (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) (hL : Cs < L) {au ap : ℝ}
    (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advSUF A L ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^ ((ap - 1) / ap))
          ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (S.rP ap ^ Cs * (S.advSPISIS Qs (S.redC A) + binomCdf S.pPreSmp Cs (Qs + 1)))
            ^ ((ap - 1) / ap)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) S.pPreSmp Qs QH := by
  classical
  set bin := binomCdf S.pPreSmp Cs (Qs + 1)
  -- Claims 10 and 11: `Pr[G₄] ≤ Pr[G₅] + p_binom ≤ Adv^{SPISIS}(C) + p_binom`
  have h10 : (Thm2.game4 S A Cs L).toOuterMeasure {x | S.EvB x} ≤
      S.advSPISIS Qs (S.redC A) + bin :=
    (S.claim10 A Cs L Qs hL).trans
      (add_le_add_left (S.claim11 A L Qs QH hA) _)
  -- Claim 9: `Pr[G₃] ≤ (r_p^{C_s} · Pr[G₄])^{(a_p-1)/a_p}`
  have h9 : (Thm2.game3 S A Cs L).toOuterMeasure {x | S.EvB x} ≤
      (S.rP ap ^ Cs * (S.advSPISIS Qs (S.redC A) + bin)) ^ ((ap - 1) / ap) :=
    (S.claim9 hap hrp A Cs L _).trans (rpow_hop_mono hap (mul_le_mul_right h10 _))
  -- the first hop `|Pr[G₀] - Pr[G₁]| ≤ Adv^{UF-CMA⋆}`, Remark 1, then Claims 7 and 8
  calc S.advSUF A L
      ≤ (Thm2.game1 S A L).toOuterMeasure {x | Thm2.Win1 S x} + S.advUFstar A L :=
        (absDiff_le_iff.1 (S.thm2_hop1 A L)).1
    _ ≤ ((S.rP ap ^ Cs * (S.advSPISIS Qs (S.redC A) + bin)) ^ ((ap - 1) / ap) + bin
          + claim7Term (Salt := Salt) S.pPreSmp Qs QH)
        + ((S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^
            ((ap - 1) / ap)) ^ ((au - 1) / au) + bin
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)) := by
        refine add_le_add ?_ (S.remark1_cap A Cs L Qs QH hau hap hA hru hrp)
        calc _ ≤ (Thm2.game2 S A L).toOuterMeasure {x | S.EvB x} +
              claim7Term (Salt := Salt) S.pPreSmp Qs QH :=
                (absDiff_le_iff.1 (S.claim7_proof Qs QH A L hA)).1
          _ ≤ ((Thm2.game3 S A Cs L).toOuterMeasure {x | S.EvB x} + bin) +
                claim7Term (Salt := Salt) S.pPreSmp Qs QH :=
              add_le_add_left (absDiff_le_iff.1 (S.claim8 A Cs L Qs QH hL hA)).1 _
          _ ≤ _ := add_le_add_left (add_le_add_left h9 _) _
    _ = _ := by ring

/-- `Adv^{SUF-CMA}` for the paper's uncapped repeat loop: the limit superior, as the cap `L` tends
to infinity, of the advantage in the game whose loop is capped at `L`. If `p_PreSmp,β > 0`, the
limit superior is a limit, and it is the advantage in the game with the uncapped loop,
`ufcmaLim` (`advSUF_tendsto` in `Uncapped.lean`). -/
def advSUFlim (A : Adversary PK M Salt C T) : ℝ≥0∞ :=
  Filter.limsup (fun L => S.advSUF A L) Filter.atTop

omit [DecidableEq T] in
/-- **Theorem 2 (strong unforgeability of CoreFalcon⁺), uncapped signing loop.** For every
`C_s`, `a_u, a_p > 1`, with `r_u`, `r_p` the maxima of Theorem 1 (assumed finite) and
`p = p_PreSmp,β`. The reduction `B` is
`redB A Cs (Cs + 1)`: for every cap `L > C_s`, `redB A Cs L = B` (`redB_eq`). The reduction `C`
of Figure 10 runs no signing loop. -/
theorem theorem2_sufcma (A : Adversary PK M Salt C T) (Cs Qs QH : ℕ) {au ap : ℝ}
    (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advSUFlim A ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs (Cs + 1))) ^
          ((ap - 1) / ap)) ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (S.rP ap ^ Cs * (S.advSPISIS Qs (S.redC A) + binomCdf S.pPreSmp Cs (Qs + 1)))
            ^ ((ap - 1) / ap)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) S.pPreSmp Qs QH := by
  rw [← S.limsup_redB A Cs fun B =>
    (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) B) ^ ((ap - 1) / ap)) ^ ((au - 1) / au)
      + binomCdf S.pPreSmp Cs (Qs + 1)
      + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
      + (S.rP ap ^ Cs * (S.advSPISIS Qs (S.redC A) + binomCdf S.pPreSmp Cs (Qs + 1)))
          ^ ((ap - 1) / ap)
      + binomCdf S.pPreSmp Cs (Qs + 1)
      + claim7Term (Salt := Salt) S.pPreSmp Qs QH]
  exact Filter.limsup_le_limsup ((Filter.eventually_gt_atTop Cs).mono fun L hL =>
    S.theorem2_cap A Cs L Qs QH hL hau hap hA hru hrp)

end Scheme

end Falcon
