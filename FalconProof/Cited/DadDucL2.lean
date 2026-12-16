import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# [DD18, Lem. 10]: the index of a sublattice

For full-rank lattices `Λ' ⊆ Λ ⊆ ℝ^ι`, `|Λ/Λ'| = det(Λ')/det(Λ)`, where `det` is the covolume
(the volume of a fundamental domain, equal to `|det B|` for any basis `B`).

Mathlib proves this as `ZLattice.covolume_div_covolume_eq_relIndex` (via
`AddSubgroup.relIndex_eq_natAbs_det`, the index as the absolute determinant of the change of
basis). This file restates it in the form used by the proof of Lemma 8 (hypothesis `hidx` of
`lemma8_relErr`, `Lattice/Quotient.lean`): `(Fintype.card G : ℝ) = det(Λ')/det(Λ)` for any
finite type `G` in bijection with `Λ/Λ'`.
-/

open ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]

/-- The quotient group `Λ/Λ'` for `Λ' ≤ Λ`. -/
abbrev LatQuot (Λ' Λ : Submodule ℤ (ι → ℝ)) : Type _ :=
  Λ.toAddSubgroup ⧸ Λ'.toAddSubgroup.addSubgroupOf Λ.toAddSubgroup

/-- **[DD18, Lem. 10], in the form of the hypothesis `hidx` of `lemma8_relErr`:** for any finite
type `G` in bijection with `Λ/Λ'`, `(|G| : ℝ) = det(Λ')/det(Λ)`. -/
theorem dadDucL2_hidx (Λ' Λ : Submodule ℤ (ι → ℝ)) [DiscreteTopology Λ'] [IsZLattice ℝ Λ']
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : Λ' ≤ Λ) {G : Type*} [Fintype G]
    (e : G ≃ LatQuot Λ' Λ) :
    (Fintype.card G : ℝ) = covolume Λ' / covolume Λ := by
  rw [Fintype.card_eq_nat_card, Nat.card_congr e]
  exact (covolume_div_covolume_eq_relIndex Λ' Λ h).symm

end Falcon
