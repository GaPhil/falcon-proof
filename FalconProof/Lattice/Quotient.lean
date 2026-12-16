import FalconProof.Renyi.RelErr

/-!
# Lemma 8: the finite-quotient part of the proof

Let `G = Λ/Λ'` for full-rank lattices `Λ' ⊆ Λ`. The paper's proof of Lemma 8 obtains from
Lemma 5 that every coset mass `ρ_{s,c}(x + Λ')` lies in `[1-ε, 1+ε] · K/det(Λ')` and that
`ρ_{s,c}(Λ)` lies in `[1-ε, 1+ε] · K/det(Λ)`, with `K = (√(2π) s)^n`. This file contains the
remaining steps, which only use these bounds, for weights `w : G → ℝ` on a finite type:
* `dQuot_bounds`: `D_{Λ/Λ'}(g) ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)] · det(Λ)/det(Λ')`;
* `lemma8_relErr`: with `|Λ/Λ'| = det(Λ')/det(Λ)`,
  `U/D ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)] ⊆ [1 - 2ε/(1-ε), 1 + 2ε/(1-ε)]`.
Lemma 8 itself, for lattices and the smoothing parameter, is `lemma8` in `Lattice/Lemma8.lean`.
-/

open Finset Real

noncomputable section

namespace Falcon

variable {G : Type*} [Fintype G]

namespace FinDist

/-- The uniform distribution `U(G)`. -/
def uniform (G : Type*) [Fintype G] [Nonempty G] : FinDist G where
  p _ := 1 / Fintype.card G
  nonneg _ := by positivity
  sum_eq_one := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp

/-- Normalise nonnegative weights with positive total into a distribution. -/
def normalize (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) (hW : 0 < ∑ g, w g) : FinDist G where
  p g := w g / ∑ g', w g'
  nonneg g := div_nonneg (hw g) hW.le
  sum_eq_one := by rw [← sum_div, div_self hW.ne']

end FinDist

open FinDist

/-- Conclusion of Lemma 5 for the cosets of `Λ'`: every coset mass is within a factor
`1 ± ε` of the common constant `C`. -/
def CosetMassesNear (w : G → ℝ) (ε C : ℝ) : Prop := ∀ g, (1 - ε) * C ≤ w g ∧ w g ≤ (1 + ε) * C

section
variable [Nonempty G] {w : G → ℝ} {ε C : ℝ}

omit [Fintype G] [Nonempty G] in
lemma CosetMassesNear.nonneg (h : CosetMassesNear w ε C) (hC : 0 < C) (hε1 : ε < 1) (g : G) :
    0 ≤ w g := le_trans (mul_nonneg (by linarith) hC.le) (h g).1

lemma CosetMassesNear.sum_pos (h : CosetMassesNear w ε C) (hC : 0 < C) (hε1 : ε < 1) :
    0 < ∑ g, w g := by
  obtain ⟨g⟩ := ‹Nonempty G›
  refine lt_of_lt_of_le ?_ (single_le_sum (fun g _ => h.nonneg hC hε1 g) (mem_univ g))
  exact lt_of_lt_of_le (mul_pos (by linarith) hC) (h g).1

/-- Proof of Lemma 8: `D_{Λ/Λ'}(g) ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)] · det(Λ)/det(Λ')`, from Lemma 5
for `Λ'` (`hΛ'`) and for `Λ` (`hΛ`), with `K = (√(2π) s)^n`. -/
lemma dQuot_bounds {K dΛ dΛ' : ℝ} (hK : 0 < K) (hd : 0 < dΛ) (hd' : 0 < dΛ') (hε : 0 ≤ ε)
    (hε1 : ε < 1) (hΛ' : CosetMassesNear w ε (K / dΛ'))
    (hΛ : (1 - ε) * (K / dΛ) ≤ ∑ g, w g ∧ ∑ g, w g ≤ (1 + ε) * (K / dΛ)) (g : G) :
    (1 - ε) / (1 + ε) * (dΛ / dΛ') ≤ w g / ∑ g', w g' ∧
      w g / ∑ g', w g' ≤ (1 + ε) / (1 - ε) * (dΛ / dΛ') := by
  have h1e : 0 < 1 - ε := by linarith
  have h1e' : 0 < 1 + ε := by linarith
  have hW : 0 < ∑ g', w g' := lt_of_lt_of_le (by positivity) hΛ.1
  have := hd.ne'
  have := hd'.ne'
  have := h1e.ne'
  have := h1e'.ne'
  constructor
  · rw [le_div_iff₀ hW]
    calc (1 - ε) / (1 + ε) * (dΛ / dΛ') * ∑ g', w g'
        ≤ (1 - ε) / (1 + ε) * (dΛ / dΛ') * ((1 + ε) * (K / dΛ)) := by gcongr; exact hΛ.2
      _ = (1 - ε) * (K / dΛ') := by
          field_simp
      _ ≤ w g := (hΛ' g).1
  · rw [div_le_iff₀ hW]
    calc w g ≤ (1 + ε) * (K / dΛ') := (hΛ' g).2
      _ = (1 + ε) / (1 - ε) * (dΛ / dΛ') * ((1 - ε) * (K / dΛ)) := by field_simp
      _ ≤ (1 + ε) / (1 - ε) * (dΛ / dΛ') * ∑ g', w g' := by gcongr; exact hΛ.1

/-- **Proof of Lemma 8, relative error.** With `|Λ/Λ'| = det(Λ')/det(Λ)` ([DD18, Lem. 10],
`hidx`), `U/D ∈ [(1-ε)/(1+ε), (1+ε)/(1-ε)] ⊆ [1 - 2ε/(1-ε), 1 + 2ε/(1-ε)]`, so
`δ_RE(U(Λ/Λ'), D_{Λ/Λ'}) ≤ 2ε/(1-ε)`. -/
theorem lemma8_relErr {K dΛ dΛ' : ℝ} (hK : 0 < K) (hd : 0 < dΛ) (hd' : 0 < dΛ') (hε : 0 ≤ ε)
    (hε1 : ε < 1) (hΛ' : CosetMassesNear w ε (K / dΛ'))
    (hΛ : (1 - ε) * (K / dΛ) ≤ ∑ g, w g ∧ ∑ g, w g ≤ (1 + ε) * (K / dΛ))
    (hidx : (Fintype.card G : ℝ) = dΛ' / dΛ) :
    PRelErrLe (uniform G).toPMF (normalize w (hΛ'.nonneg (div_pos hK hd') hε1)
      (hΛ'.sum_pos (div_pos hK hd') hε1)).toPMF (2 * ε / (1 - ε)) := by
  intro g
  obtain ⟨hlo, hhi⟩ := dQuot_bounds hK hd hd' hε hε1 hΛ' hΛ g
  rw [FinDist.toPMF_toReal, FinDist.toPMF_toReal]
  change |1 / (Fintype.card G : ℝ) - w g / ∑ g', w g'| ≤ 2 * ε / (1 - ε) * (w g / ∑ g', w g')
  set D := w g / ∑ g', w g'
  have hU : 1 / (Fintype.card G : ℝ) = dΛ / dΛ' := by rw [hidx, one_div_div]
  rw [hU]
  have h1e : 0 < 1 - ε := by linarith
  have hD : 0 ≤ D := div_nonneg (hΛ'.nonneg (div_pos hK hd') hε1 g)
    (hΛ'.sum_pos (div_pos hK hd') hε1).le
  have hr : 0 < dΛ / dΛ' := div_pos hd hd'
  have := hd.ne'
  have := hd'.ne'
  have := h1e.ne'
  have : 1 + ε ≠ 0 := by linarith
  -- `U/D ≤ (1+ε)/(1-ε) = 1 + 2ε/(1-ε)` and `U/D ≥ (1-ε)/(1+ε) ≥ 1 - 2ε/(1-ε)`
  have e1 : (1 + ε) / (1 - ε) = 1 + 2 * ε / (1 - ε) := by field_simp; ring
  have e2 : 1 - 2 * ε / (1 - ε) ≤ (1 - ε) / (1 + ε) := by
    rw [sub_le_iff_le_add, div_add_div _ _ (by linarith : (1 + ε) ≠ 0) h1e.ne',
      le_div_iff₀ (mul_pos (by linarith) h1e)]
    nlinarith [sq_nonneg ε]
  have hup : dΛ / dΛ' ≤ (1 + 2 * ε / (1 - ε)) * D := by
    rw [← e1]
    calc dΛ / dΛ' = (1 + ε) / (1 - ε) * ((1 - ε) / (1 + ε) * (dΛ / dΛ')) := by field_simp
      _ ≤ (1 + ε) / (1 - ε) * D := by gcongr
  have hdown : (1 - 2 * ε / (1 - ε)) * D ≤ dΛ / dΛ' := by
    rcases le_total 0 (1 - 2 * ε / (1 - ε)) with h0 | h0
    · calc (1 - 2 * ε / (1 - ε)) * D ≤ (1 - ε) / (1 + ε) * D := by gcongr
        _ ≤ (1 - ε) / (1 + ε) * ((1 + ε) / (1 - ε) * (dΛ / dΛ')) := by gcongr
        _ = dΛ / dΛ' := by field_simp
    · nlinarith
  rw [abs_le]
  constructor <;> nlinarith

end

end Falcon
