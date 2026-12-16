import Mathlib

/-!
# Finite distributions

Distributions on a finite type, given by real weights (`FinDist`). Lemmas 8, 9 and Corollary 2
(`Lattice/`) use them for the uniform distribution and the laws of the syndromes; their Rényi
divergence is that of Definition 8, `prenyi` (`Renyi/PMF.lean`), of the `PMF`s `FinDist.toPMF`
(`Renyi/RelErr.lean`).
-/

open Finset Real

noncomputable section

namespace Falcon

/-- A probability distribution on a finite type, given by real weights. -/
structure FinDist (α : Type*) [Fintype α] where
  /-- The probability mass function. -/
  p : α → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x, p x = 1

namespace FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

instance : CoeFun (FinDist α) (fun _ => α → ℝ) := ⟨FinDist.p⟩

end FinDist

open FinDist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Pointwise identity `q * (p / q)^a = p^a / q^(a-1)`, valid when `q = 0 → p = 0`. -/
lemma mul_div_rpow_eq {a p q : ℝ} (ha : 1 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : q = 0 → p = 0) : q * (p / q) ^ a = p ^ a / q ^ (a - 1) := by
  rcases hq.eq_or_lt with h | h
  · subst h
    simp [hpq rfl, zero_rpow (by linarith : a ≠ 0)]
  · rw [div_rpow hp h.le, rpow_sub h, rpow_one]
    field_simp

end Falcon
