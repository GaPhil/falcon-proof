import FalconProof.Lattice.Lemma8
import FalconProof.Cited.Qary

/-!
# Lemma 9: Rényi uniformity of the syndromes `A e mod q`

For `A ∈ ℤ_q^{n×m}` (`m = |ι|`), `Λ⊥(A) = {e ∈ ℤ^m : A e ≡ 0 mod q}` is the full-rank lattice
`qaryLat A`, and `ℤ^m` is `zLat ι` (both in `Cited/Qary.lean`, with `det(Λ⊥(A)) = q^n` when the
columns of `A` generate `ℤ_q^n`, `covolume_qaryLat`).

* `span_col_eq_top_iff`: the columns of `A` generate `ℤ_q^n` iff `e ↦ A e mod q` is surjective
  on `ℤ^m`.
* `syndEquiv`: `ℤ^m/Λ⊥(A) ≅ ℤ_q^n`, `e + Λ⊥(A) ↦ A e mod q`.
* `lemma9`: for `e ← D_{ℤ^m,s}` and `s ≥ η_ε(Λ⊥(A))`, `R_a(U(ℤ_q^n) ‖ Q) ≤ 1 + 2aε²/(1-ε)²`,
  where `Q` is the law of `A e mod q`.

As in the paper, the proof identifies `U(ℤ_q^n)` with `U(ℤ^m/Λ⊥(A))` and `Q` with
`D_{ℤ^m/Λ⊥(A),s}` through `syndEquiv`, and applies Lemma 8 with `Λ = ℤ^m`, `Λ' = Λ⊥(A)` and
`c = 0`.
-/

open Real Finset Matrix ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι] {n q : ℕ}

/-- The columns of `A` generate `ℤ_q^n` iff every `u ∈ ℤ_q^n` is a syndrome `A e mod q` of some
`e ∈ ℤ^m`. -/
lemma span_col_eq_top_iff [NeZero q] (A : Matrix (Fin n) ι (ZMod q)) :
    Submodule.span (ZMod q) (Set.range A.col) = ⊤ ↔ Function.Surjective (synd A) := by
  rw [← range_mulVecLin, LinearMap.range_eq_top]
  constructor
  · intro hA u
    obtain ⟨y, hy⟩ := hA u
    refine ⟨fun i => ((y i).val : ℤ), ?_⟩
    rw [← hy, synd, mulVecLin_apply]
    congr 1
    funext i
    simp
  · intro hA u
    obtain ⟨x, hx⟩ := hA u
    exact ⟨_, hx⟩

/-- The syndrome of a vector of `ℤ^m ⊆ ℝ^m`, as a group homomorphism. -/
def syndHom (A : Matrix (Fin n) ι (ZMod q)) : (zLat ι).toAddSubgroup →+ (Fin n → ZMod q) where
  toFun v := synd A (zfloor (v : ι → ℝ))
  map_zero' := by
    have : zfloor ((0 : (zLat ι).toAddSubgroup) : ι → ℝ) = 0 := by funext i; simp [zfloor]
    simp only [this, synd_zero]
  map_add' v w := by
    obtain ⟨x, hx⟩ := (mem_zLat_iff _).1 v.2
    obtain ⟨y, hy⟩ := (mem_zLat_iff _).1 w.2
    have hxy : ((v + w : (zLat ι).toAddSubgroup) : ι → ℝ) = zcast (x + y) := by
      rw [AddSubgroup.coe_add, ← hx, ← hy]; funext i; simp [zcast]
    rw [hxy, ← hx, ← hy, zfloor_zcast, zfloor_zcast, zfloor_zcast, synd_add]

lemma ker_syndHom (A : Matrix (Fin n) ι (ZMod q)) :
    (syndHom A).ker = (qaryLat A).toAddSubgroup.addSubgroupOf (zLat ι).toAddSubgroup := by
  ext v
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  obtain ⟨x, hx⟩ := (mem_zLat_iff _).1 v.2
  change synd A (zfloor (v : ι → ℝ)) = 0 ↔ (v : ι → ℝ) ∈ qaryLat A
  rw [← hx, zfloor_zcast]
  constructor
  · intro h0; exact ⟨x, rfl, h0⟩
  · rintro ⟨y, hy, h0⟩
    have : y = x := by
      have := congrArg zfloor hy
      rwa [zfloor_zcast, zfloor_zcast] at this
    rwa [← this]

lemma syndHom_surjective (A : Matrix (Fin n) ι (ZMod q)) (hA : Function.Surjective (synd A)) :
    Function.Surjective (syndHom A) := by
  intro u
  obtain ⟨x, rfl⟩ := hA u
  refine ⟨⟨zcast x, (mem_zLat_iff _).2 ⟨x, rfl⟩⟩, ?_⟩
  change synd A (zfloor (zcast x)) = synd A x
  rw [zfloor_zcast]

/-- `ℤ^m/Λ⊥(A) ≅ ℤ_q^n` via `e + Λ⊥(A) ↦ A e mod q`, when the syndromes cover `ℤ_q^n`. -/
def syndEquiv (A : Matrix (Fin n) ι (ZMod q)) (hA : Function.Surjective (synd A)) :
    LatQuot (qaryLat A) (zLat ι) ≃ (Fin n → ZMod q) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (ker_syndHom A).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (syndHom_surjective A hA))).toEquiv

lemma syndEquiv_apply (A : Matrix (Fin n) ι (ZMod q)) (hA : Function.Surjective (synd A))
    (g : LatQuot (qaryLat A) (zLat ι)) :
    syndEquiv A hA g = synd A (zfloor (cosetRep (qaryLat A) (zLat ι) g)) := by
  conv_lhs => rw [← Quotient.out_eq g]
  rfl

/-- `D_{ℤ^m/Λ⊥(A),s}` is the law `Q` of `A e mod q` for `e ← D_{ℤ^m,s}`, under `syndEquiv`. -/
lemma syndromeDist_syndEquiv [NeZero q] (A : Matrix (Fin n) ι (ZMod q))
    (hA : Function.Surjective (synd A)) {s : ℝ} (hs : 0 < s) (g : LatQuot (qaryLat A) (zLat ι)) :
    letI := latQuotFintype (qaryLat A) (zLat ι) (qaryLat_le A)
    syndromeDist hs (synd A) (syndEquiv A hA g) =
      dQuot (qaryLat A) (zLat ι) (qaryLat_le A) hs 0 g := by
  rw [syndromeDist_apply, syndEquiv_apply]
  change _ = cosetMass (qaryLat A) (zLat ι) s 0 g / ∑' v : zLat ι, rhoR s ((v : ι → ℝ) - 0)
  obtain ⟨t, ht⟩ := (mem_zLat_iff (cosetRep (qaryLat A) (zLat ι) g)).1
    (Quotient.out g).2
  rw [← ht, zfloor_zcast, fibreMass_eq_qary, ← tsum_zLat (fun v => rhoR s (v - 0))]
  congr 1
  · refine tsum_congr fun v => ?_
    rw [cosetRep] at ht
    simp only [cosetRep, ← ht, sub_zero, sub_neg_eq_add]
  · exact tsum_congr fun x => by rw [sub_zero]; rfl

/-- **Lemma 9 (Rényi divergence, adapted from [GPV08, Lem. 5.2]).** If the columns of
`A ∈ ℤ_q^{n×m}` generate `ℤ_q^n`, `a ∈ [2, ∞)`, `ε ∈ (0, 1/2)` and `s ≥ η_ε(Λ⊥(A))`, then for
`e ← D_{ℤ^m,s}`, the distribution `P = U(ℤ_q^n)` and the distribution `Q` of the syndromes
`u = A e mod q`, `R_a(P ‖ Q) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem lemma9 [NeZero q] (A : Matrix (Fin n) ι (ZMod q))
    (hA : Submodule.span (ZMod q) (Set.range A.col) = ⊤) {s ε a : ℝ} (hs : 0 < s) (ha : 2 ≤ a)
    (hε : 0 < ε) (hε1 : ε < 1 / 2) (hη : smoothingL (qaryLat A) ε ≤ s) :
    prenyi a (FinDist.uniform (Fin n → ZMod q)).toPMF (syndromeDist hs (synd A)).toPMF ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  -- the set of syndromes of `A` is `ℤ_q^n`
  have hA' := (span_col_eq_top_iff A).1 hA
  let _ := latQuotFintype (qaryLat A) (zLat ι) (qaryLat_le A)
  -- `ℤ^m/Λ⊥ ≅ ℤ_q^n` turns `U(ℤ^m/Λ⊥)` into `P` and `D_{ℤ^m/Λ⊥,s}` into `Q`
  rw [prenyi_congr_equiv (syndEquiv A hA') (FinDist.uniform _).toPMF
    (dQuot (qaryLat A) (zLat ι) (qaryLat_le A) hs 0).toPMF _ _
    (fun g => by
      simp only [FinDist.toPMF, PMF.ofFintype_apply, FinDist.uniform]
      rw [Fintype.card_congr (syndEquiv A hA')])
    (fun g => by
      simp only [FinDist.toPMF, PMF.ofFintype_apply]
      rw [syndromeDist_syndEquiv A hA' hs])]
  -- Lemma 8 with `Λ = ℤ^m`, `Λ' = Λ⊥(A)` and `c = 0`
  exact lemma8 (qaryLat A) (zLat ι) (qaryLat_le A) hs ha hε hε1 hη 0

end Falcon
