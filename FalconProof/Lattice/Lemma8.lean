import FalconProof.Cited.Lemma5Coset

/-!
# Lemma 8: Rényi divergence of a Gaussian sample over `Λ/Λ'`

Let `Λ' ⊆ Λ ⊆ ℝ^ι` be full-rank lattices (`IsZLattice ℝ Λ`, discrete) and `G = Λ/Λ'`
(`LatQuot Λ' Λ`), which is finite (`finite_latQuot`).

* `dQuot`: `D_{Λ/Λ',s,c}(x + Λ') = ρ_{s,c}(x + Λ')/ρ_{s,c}(Λ)`, as in the paper's proof of Lemma 8.
* `lemma8`: for `a ≥ 2`, `ε ∈ (0, 1/2)`, `s ≥ η_ε(Λ')` and every centre `c`,
  `R_a(U(Λ/Λ') ‖ D_{Λ/Λ',s,c}) ≤ 1 + 2aε²/(1-ε)²`.

The proof follows the paper: `η_ε(Λ) ≤ η_ε(Λ') ≤ s` (`smoothingL_mono`), Lemma 5 (`lemma5`) for
`Λ` and for the cosets of `Λ'`, `|Λ/Λ'| = det(Λ')/det(Λ)` ([DD18, Lem. 10], `dadDucL2_hidx`),
the bounds on `U/D` (`lemma8_relErr`), and Lemma 6 with `δ = 2ε/(1-ε)` (`prenyi_le_of_pRelErr_le`).
-/

open Real Finset ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]
variable (Λ' Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
  [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- `Λ/Λ'` as a finite type (`finite_latQuot`). -/
abbrev latQuotFintype (h : Λ' ≤ Λ) : Fintype (LatQuot Λ' Λ) :=
  @Fintype.ofFinite _ (finite_latQuot Λ' Λ h)

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
lemma cosetMass_pos {s : ℝ} (hs : 0 < s) (c : ι → ℝ) (g : LatQuot Λ' Λ) :
    0 < cosetMass Λ' Λ s c g := by
  have h := summable_lattice Λ' hs (c - cosetRep Λ' Λ g)
  have e : ∀ v : Λ', rhoR s ((v : ι → ℝ) - (c - cosetRep Λ' Λ g)) =
      rhoR s ((v : ι → ℝ) + cosetRep Λ' Λ g - c) := fun v => by congr 1; abel
  simp only [e] at h
  exact h.tsum_pos (fun _ => (rhoR_pos _ _).le) 0 (rhoR_pos _ _)

omit [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] in
lemma rhoLat_pos {s : ℝ} (hs : 0 < s) (c : ι → ℝ) : 0 < ∑' v : Λ, rhoR s ((v : ι → ℝ) - c) :=
  (summable_lattice Λ hs c).tsum_pos (fun _ => (rhoR_pos _ _).le) 0 (rhoR_pos _ _)

/-- The discrete Gaussian over `Λ/Λ'`:
`D_{Λ/Λ',s,c}(x + Λ') = ρ_{s,c}(x + Λ')/ρ_{s,c}(Λ)` for `x ∈ Λ`. -/
def dQuot (h : Λ' ≤ Λ) {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    letI := latQuotFintype Λ' Λ h
    FinDist (LatQuot Λ' Λ) :=
  letI := latQuotFintype Λ' Λ h
  { p := fun g => cosetMass Λ' Λ s c g / ∑' v : Λ, rhoR s ((v : ι → ℝ) - c)
    nonneg := fun g => div_nonneg (cosetMass_pos Λ' Λ hs c g).le (rhoLat_pos Λ hs c).le
    sum_eq_one := by
      rw [← sum_div, sum_cosetMass Λ' Λ h hs c, div_self (rhoLat_pos Λ hs c).ne'] }

/-- **Lemma 8 (Rényi divergence of a Gaussian sample over `Λ/Λ'`, adapted from
[GPV08, Cor. 2.8]).** Let `Λ' ⊆ Λ` be full-rank lattices in `ℝ^ι`. Then for any `a ∈ [2, ∞)`,
`ε ∈ (0, 1/2)`, `s ≥ η_ε(Λ')` and `c ∈ ℝ^ι`,
`R_a(U(Λ/Λ') ‖ D_{Λ/Λ',s,c}) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem lemma8 (h : Λ' ≤ Λ) {s ε a : ℝ} (hs : 0 < s) (ha : 2 ≤ a) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hη : smoothingL Λ' ε ≤ s) (c : ι → ℝ) :
    letI := latQuotFintype Λ' Λ h
    prenyi a (FinDist.uniform (LatQuot Λ' Λ)).toPMF (dQuot Λ' Λ h hs c).toPMF ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  let _ := latQuotFintype Λ' Λ h
  have hε1' : ε < 1 := by linarith
  set K := (√(2 * π) * s) ^ Fintype.card ι
  have hK : 0 < K := by positivity
  -- `Λ' ⊆ Λ` gives `η_ε(Λ) ≤ η_ε(Λ') ≤ s`, so Lemma 5 applies to `Λ`
  have hηΛ : smoothingL Λ ε ≤ s := (smoothingL_mono Λ' Λ h hε).trans hη
  have hΛ := lemma5 Λ hs hε hε1' hηΛ c
  rw [← sum_cosetMass Λ' Λ h hs c] at hΛ
  -- `s ≥ η_ε(Λ')`: Lemma 5 for `Λ'` with centre `c - x` gives the mass of the coset `x + Λ'`
  have hΛ' : CosetMassesNear (cosetMass Λ' Λ s c) ε (K / covolume Λ') := fun g => by
    have h5 := lemma5 Λ' hs hε hε1' hη (c - cosetRep Λ' Λ g)
    have e : ∀ v : Λ', rhoR s ((v : ι → ℝ) - (c - cosetRep Λ' Λ g)) =
        rhoR s ((v : ι → ℝ) + cosetRep Λ' Λ g - c) := fun v => by congr 1; abel
    simp only [e] at h5
    exact h5
  -- [DD18, Lem. 10]: `|Λ/Λ'| = det(Λ')/det(Λ)`
  have hidx := dadDucL2_hidx Λ' Λ h (Equiv.refl _)
  -- `U/D ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)] ⊆ [1 - 2ε/(1-ε), 1 + 2ε/(1-ε)]`
  have hRE := lemma8_relErr hK (covolume_pos Λ) (covolume_pos Λ') hε.le hε1' hΛ' hΛ hidx
  have hRE' : PRelErrLe (FinDist.uniform (LatQuot Λ' Λ)).toPMF (dQuot Λ' Λ h hs c).toPMF
      (2 * ε / (1 - ε)) := by
    intro g
    have hD : dQuot Λ' Λ h hs c g = cosetMass Λ' Λ s c g / ∑ g', cosetMass Λ' Λ s c g' := by
      change _ / _ = _
      rw [sum_cosetMass Λ' Λ h hs c]
    have := hRE g
    rw [FinDist.toPMF_toReal, FinDist.toPMF_toReal] at this ⊢
    rw [hD]
    exact this
  set U := (FinDist.uniform (LatQuot Λ' Λ)).toPMF
  set D := (dQuot Λ' Λ h hs c).toPMF
  -- Lemma 6 with `δ = 2ε/(1-ε)`: `sup(U) = sup(D) = Λ/Λ'` and `δ_RE(U, D) ≤ 2ε/(1-ε)`
  have h1e : 0 < 1 - ε := by linarith
  have hsup : U.support = D.support := by
    refine le_antisymm (support_subset_of_PRelErrLe hRE') fun g _ => ?_
    rw [PMF.mem_support_iff]
    simp only [U, FinDist.toPMF, FinDist.uniform, PMF.ofFintype_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hbound : 1 + a * (2 * ε / (1 - ε)) ^ 2 / 2 = 1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2 := by
    rw [div_pow]; ring
  rw [← hbound]
  exact prenyi_le_of_pRelErr_le hsup (div_nonneg (by linarith) h1e.le)
    (pRelErr_le_of_PRelErrLe hRE') ha

end Falcon
