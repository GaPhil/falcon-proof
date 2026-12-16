import FalconProof.Cited.Qary
import FalconProof.Instance.Falcon

/-!
# The tail of `D_{Λ_c}` for the concrete scheme

For CoreFalcon⁺ over `R_q` (`falcon`, `Instance/Falcon.lean`), `D_{Λ_c}` (`dLat pk c`) is the
Gaussian `D_{ℤ^{2n}, s}` conditioned on the coset `f_h⁻¹(c) = Λ_{h,q} + t`
(`condFib_gauss_apply`). So a bound `Y` on the Gaussian mass of the points of the coset of `ℓ₂`
norm `> β`, divided by `ρ_s(Λ_{h,q} + t)`, gives `Pr_{D_{Λ_c}}[‖v‖₂ > β] ≤ Y` (`dLat_tail_le_of`).
With Lemma 2 (`tail_qary_lemma2`) this is the hypothesis `hL2` of Table 3 (`falcon_lemma2`,
`Instance/Table3.lean`).
-/

open scoped ENNReal
open Real Finset Matrix

noncomputable section

namespace Falcon

section CondFib

variable {ι : Type} [Fintype ι] {G : Type} [Fintype G] [DecidableEq G] {s : ℝ}

/-- `D_{ℤ^ι,s}` conditioned on `g⁻¹(c)` gives `v` the weight `ρ_s(v)/ρ_s(g⁻¹(c))` on the fibre. -/
lemma condFib_gauss_apply (hs : 0 < s) (g : (ι → ℤ) → G) (c : G) (hc : 0 < fibreMass g s c)
    (v : ι → ℤ) :
    condFib (gaussPMF hs) g c v =
      ENNReal.ofReal (if c = g v then rho s v / fibreMass g s c else 0) := by
  have hZ := tsum_rho_pos (ι := ι) hs
  have hmap : ((gaussPMF hs).map g c).toReal = fibreMass g s c / ∑' y : ι → ℤ, rho s y := by
    rw [gaussPMF_map_toReal, syndromeDist_apply]
  have hm0 : (gaussPMF hs).map g c ≠ 0 := by
    intro h0
    rw [h0, ENNReal.toReal_zero] at hmap
    have := div_pos hc hZ
    linarith
  have hmeq : (gaussPMF hs).map g c =
      ENNReal.ofReal (fibreMass g s c / ∑' y : ι → ℤ, rho s y) := by
    rw [← hmap, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  unfold condFib
  rw [dif_neg hm0, PMF.normalize_apply, ← PMF.map_apply, hmeq]
  by_cases h : c = g v
  · subst h
    simp only [ite_true]
    rw [gaussPMF_apply, ← ENNReal.ofReal_inv_of_pos (div_pos hc hZ),
      ← ENNReal.ofReal_mul (div_nonneg (rho_pos s v).le hZ.le)]
    congr 1
    field_simp
  · simp [h]

end CondFib

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

/-- The tail of `D_{Λ_c}` for the concrete scheme: a bound `Y` on the Gaussian mass of the long
vectors of the coset `Λ_{h,q} + t = f_h⁻¹(c)`, divided by `ρ_s(Λ_{h,q} + t)`, bounds
`Pr_{D_{Λ_c}}[‖v‖₂ > β] ≤ Y`. -/
theorem dLat_tail_le_of {SK M Salt : Type} (β s : ℝ) (hs : 0 < s) (gen : PMF (SK × Rq n q))
    (preSmp : SK → Rq n q → PMF (Fin n ⊕ Fin n → ℤ)) (pk : Rq n q) (c : Rq n q) (Y : ℝ)
    (hY : ∀ t, ntruEval n q pk t = c →
      (∑' x : Fin n ⊕ Fin n → ℤ, (if synd (ntruMat n q pk) x = synd (ntruMat n q pk) t then
        (if β ^ 2 < sqNorm (zcast x) then rho s x else 0) else 0)) /
        fibreMass (synd (ntruMat n q pk)) s (synd (ntruMat n q pk) t) ≤ Y) :
    ((falcon n q SK M Salt β s hs gen preSmp).dLat pk c).toOuterMeasure
        {v | (falcon n q SK M Salt β s hs gen preSmp).short v = false} ≤
      ENNReal.ofReal Y := by
  classical
  set A := ntruMat n q pk
  set g := ntruEval n q pk
  set e := (coeffBasis n (ZMod q)).equivFun.toEquiv
  have hfe : ∀ v, e (g v) = synd A v := equivFun_ntruEval n q pk
  -- a preimage `t` of `c`
  obtain ⟨t, ht⟩ := synd_ntruMat_surjective n q pk (e c)
  have hgt : g t = c := e.injective (by rw [hfe, ht])
  have hfib : fibreMass g s c = fibreMass (synd A) s (synd A t) := by
    rw [← hgt, ← fibreMass_comp_equiv e g s (g t)]
    congr 1
    · exact funext hfe
    · exact hfe t
  have hF : 0 < fibreMass g s c := by
    refine (summable_fibre hs g c).tsum_pos (fun x => by split_ifs <;> simp [(rho_pos s x).le])
      t ?_
    simp only [hgt, ite_true]; exact rho_pos s t
  set F := fibreMass g s c
  -- the probability as a real sum
  have hdLat : (falcon n q SK M Salt β s hs gen preSmp).dLat pk c =
      condFib (gaussPMF hs) g c := rfl
  have hshort : ∀ v, ((falcon n q SK M Salt β s hs gen preSmp).short v = false) ↔
      β ^ 2 < sqNorm (zcast v) := by
    intro v
    change decide (∑ i, ((v i : ℤ) : ℝ) ^ 2 ≤ β ^ 2) = false ↔ _
    rw [decide_eq_false_iff_not, not_le]
    rfl
  set f : (Fin n ⊕ Fin n → ℤ) → ℝ := fun v =>
    if synd A v = synd A t then (if β ^ 2 < sqNorm (zcast v) then rho s v else 0) else 0
  have hterm : ∀ v, Set.indicator {v | (falcon n q SK M Salt β s hs gen preSmp).short v = false}
      (condFib (gaussPMF hs) g c) v = ENNReal.ofReal (f v / F) := by
    intro v
    have hc : c = g v ↔ synd A v = synd A t := by
      rw [← hgt, ← hfe, ← hfe]
      exact ⟨fun h => by rw [h], fun h => e.injective h.symm⟩
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hshort, f]
    rw [condFib_gauss_apply hs g c hF v]
    by_cases h1 : β ^ 2 < sqNorm (zcast v) <;> by_cases h2 : synd A v = synd A t <;>
      simp [h1, h2, hc, F]
  have hf0 : ∀ v, 0 ≤ f v := fun v => by simp only [f]; split_ifs <;> simp [(rho_pos s v).le]
  have hfs : Summable f := (summable_rho hs).of_nonneg_of_le hf0 (fun v => by
    simp only [f]; split_ifs <;> simp [(rho_pos s v).le])
  rw [hdLat, PMF.toOuterMeasure_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun v => div_nonneg (hf0 v) hF.le) (hfs.div_const F)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [tsum_div_const, hfib]
  exact hY t hgt

end Falcon
