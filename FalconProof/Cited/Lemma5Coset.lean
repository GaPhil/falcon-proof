import FalconProof.Cited.LatticeGauss
import FalconProof.Cited.DadDucL2
import FalconProof.Lattice.Quotient

/-!
# The cosets of `Λ'` in `Λ` (used in the proof of Lemma 8)

Let `Λ' ⊆ Λ ⊆ ℝ^ι` be full-rank lattices and `G = Λ/Λ'` (`LatQuot Λ' Λ`, finite by
`finite_latQuot`). The coset of `g ∈ G` has Gaussian mass
`cosetMass Λ' Λ s c g = ρ_{s,c}(x_g + Λ')`, where `x_g ∈ Λ` is a representative of `g`.

* `smoothingL_mono`: `η_ε(Λ) ≤ η_ε(Λ')` (since `Λ* ⊆ Λ'*`), as in the paper's proof of Lemma 8.
* `sum_cosetMass`: the cosets partition `Λ`, `∑_g ρ_{s,c}(x_g + Λ') = ρ_{s,c}(Λ)`.
-/

open MeasureTheory Real Finset Matrix ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]
variable (Λ' Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
  [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- `Λ/Λ'` is finite for full-rank lattices `Λ' ⊆ Λ`. -/
theorem finite_latQuot (h : Λ' ≤ Λ) : Finite (LatQuot Λ' Λ) := by
  have hpos : (0 : ℝ) < Nat.card (LatQuot Λ' Λ) := by
    have e : (Nat.card (LatQuot Λ' Λ) : ℝ) = covolume Λ' / covolume Λ :=
      (covolume_div_covolume_eq_relIndex Λ' Λ h).symm
    rw [e]
    exact div_pos (covolume_pos Λ') (covolume_pos Λ)
  exact Nat.finite_of_card_ne_zero (by exact_mod_cast hpos.ne')

/-- The representative `x_g ∈ Λ` of a coset `g ∈ Λ/Λ'`, as a vector of `ℝ^ι`. -/
def cosetRep (g : LatQuot Λ' Λ) : ι → ℝ := ((Quotient.out g : Λ.toAddSubgroup) : ι → ℝ)

/-- `ρ_{s,c}(x_g + Λ') = ∑_{v ∈ Λ'} ρ_s(v + x_g - c)`. -/
def cosetMass (s : ℝ) (c : ι → ℝ) (g : LatQuot Λ' Λ) : ℝ :=
  ∑' v : Λ', rhoR s ((v : ι → ℝ) + cosetRep Λ' Λ g - c)

omit [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `Λ* ⊆ Λ'*` for `Λ' ⊆ Λ`. -/
lemma dualLat_mono (h : Λ' ≤ Λ) : dualLat Λ ⊆ dualLat Λ' := fun _ hw v hv => hw v (h hv)

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ρ_{1/(2πs)}(Λ'* ∖ {0})` for `Λ' ⊆ Λ`. -/
lemma dualMassL_mono (h : Λ' ≤ Λ) {s : ℝ} (hs : 0 < s) : dualMassL Λ s ≤ dualMassL Λ' s := by
  classical
  obtain ⟨lam, hlam, hD⟩ := exists_lam_dual Λ'
  set F : (ι → ℝ) → ℝ := fun w => if w = 0 then 0 else rhoR (1 / (2 * π * s)) w
  have hF0 : ∀ w, 0 ≤ F w := fun w => by simp only [F]; split_ifs <;> simp [(rhoR_pos _ _).le]
  have hS' : Summable fun w : dualLat Λ' => F w := by
    rw [← (dualEquiv Λ').summable_iff]
    refine (summable_dualMassMat hlam hD hs).congr fun m => ?_
    simp only [F, Function.comp_apply]
    by_cases hm : m = 0
    · subst hm; simp [(dualEquiv_eq_zero_iff Λ' 0).2 rfl]
    · simp only [(dualEquiv_eq_zero_iff Λ' m), hm, ite_false]; rfl
  change ∑' w : dualLat Λ, F w ≤ ∑' w : dualLat Λ', F w
  rw [tsum_subtype (dualLat Λ) F, tsum_subtype (dualLat Λ') F]
  have hS'' : Summable ((dualLat Λ').indicator F) := (summable_subtype_iff_indicator).1 hS'
  refine Summable.tsum_le_tsum (fun w => ?_) (hS''.of_nonneg_of_le
    (fun w => Set.indicator_nonneg (fun w _ => hF0 w) w)
    (fun w => Set.indicator_le_indicator_of_subset (dualLat_mono Λ' Λ h) (fun w => hF0 w) w)) hS''
  exact Set.indicator_le_indicator_of_subset (dualLat_mono Λ' Λ h) (fun w => hF0 w) w

omit [DiscreteTopology Λ] [IsZLattice ℝ Λ] in
/-- `η_ε(Λ) ≤ η_ε(Λ')` for `Λ' ⊆ Λ` and `ε > 0`. -/
theorem smoothingL_mono (h : Λ' ≤ Λ) {ε : ℝ} (hε : 0 < ε) :
    smoothingL Λ ε ≤ smoothingL Λ' ε := by
  classical
  obtain ⟨lam, hlam, hD⟩ := exists_lam_dual Λ'
  have hne : {s : ℝ | 0 < s ∧ dualMassL Λ' s ≤ ε}.Nonempty := by
    obtain ⟨s, hs, hd⟩ := dualMassMat_set_nonempty hlam hD hε
    exact ⟨s, hs, by rwa [dualMassL_eq]⟩
  refine csInf_le_csInf ⟨0, fun _ h => h.1.le⟩ hne fun s ⟨hs, hd⟩ => ⟨hs, ?_⟩
  exact (dualMassL_mono Λ' Λ h hs).trans hd

omit [DiscreteTopology Λ'] [IsZLattice ℝ Λ'] in
/-- The cosets partition `Λ`: `∑_{g ∈ Λ/Λ'} ρ_{s,c}(x_g + Λ') = ρ_{s,c}(Λ)`. -/
theorem sum_cosetMass (h : Λ' ≤ Λ) [Fintype (LatQuot Λ' Λ)] {s : ℝ} (hs : 0 < s) (c : ι → ℝ) :
    ∑ g, cosetMass Λ' Λ s c g = ∑' u : Λ, rhoR s ((u : ι → ℝ) - c) := by
  set H := Λ.toAddSubgroup
  set K := Λ'.toAddSubgroup.addSubgroupOf H
  -- `Λ ≃ (Λ/Λ') × Λ'`
  have hmem : ∀ u : H, ((u : ι → ℝ) - cosetRep Λ' Λ (QuotientAddGroup.mk u)) ∈ Λ' := by
    intro u
    have h1 : QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk u : H ⧸ K)) =
        (QuotientAddGroup.mk u : H ⧸ K) := Quotient.out_eq _
    rw [QuotientAddGroup.eq] at h1
    have h2 := (AddSubgroup.mem_addSubgroupOf).1 h1
    have h3 : ((-(Quotient.out (QuotientAddGroup.mk u : H ⧸ K)) + u : H) : ι → ℝ) ∈ Λ' := h2
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg] at h3
    rw [cosetRep]
    convert h3 using 1
    abel
  let Φ : (LatQuot Λ' Λ) × Λ' ≃ H :=
    { toFun := fun p => ⟨cosetRep Λ' Λ p.1 + (p.2 : ι → ℝ),
        H.add_mem (Quotient.out p.1).2 (h p.2.2)⟩
      invFun := fun u => (QuotientAddGroup.mk u, ⟨_, hmem u⟩)
      left_inv := fun p => by
        obtain ⟨g, v⟩ := p
        have hg : (QuotientAddGroup.mk (⟨cosetRep Λ' Λ g + (v : ι → ℝ),
            H.add_mem (Quotient.out g).2 (h v.2)⟩ : H) : H ⧸ K) = g := by
          conv_rhs => rw [← Quotient.out_eq g]
          change _ = (QuotientAddGroup.mk (Quotient.out g) : H ⧸ K)
          rw [QuotientAddGroup.eq]
          refine (AddSubgroup.mem_addSubgroupOf).2 ?_
          simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
          rw [cosetRep]
          have key : ∀ x : ι → ℝ, -(x + (v : ι → ℝ)) + x = -(v : ι → ℝ) := fun x => by abel
          rw [key]
          exact Λ'.neg_mem v.2
        refine Prod.ext hg (Subtype.ext ?_)
        simp only
        rw [hg]
        abel
      right_inv := fun u => by
        apply Subtype.ext
        simp only
        abel }
  have hsumH : Summable fun u : H => rhoR s ((u : ι → ℝ) - c) :=
    (summable_lattice Λ hs c)
  have hT : ∑' u : Λ, rhoR s ((u : ι → ℝ) - c) = ∑' u : H, rhoR s ((u : ι → ℝ) - c) := rfl
  rw [hT, ← Φ.tsum_eq]
  have hsumP : Summable fun p : (LatQuot Λ' Λ) × Λ' => rhoR s ((Φ p : ι → ℝ) - c) :=
    Φ.summable_iff.2 hsumH
  rw [hsumP.tsum_prod, tsum_fintype]
  refine sum_congr rfl fun g _ => tsum_congr fun v => ?_
  simp only [Φ, Equiv.coe_fn_mk]
  congr 1
  abel

end Falcon
