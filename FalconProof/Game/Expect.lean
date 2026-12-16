import FalconProof.Game.Oracle

/-!
# Expectations under `PMF` combinators, and `run` of a composed tree
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {β γ : Type}

lemma tsum_bind_mul (P : PMF β) (k : β → PMF γ) (g : γ → ℝ≥0∞) :
    ∑' x, (P.bind k) x * g x = ∑' y, P y * ∑' x, k y x * g x := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => tsum_congr fun x => by ring

lemma tsum_pure_mul (a : β) (g : β → ℝ≥0∞) : ∑' x, (PMF.pure a) x * g x = g a := by
  classical
  rw [tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

lemma tsum_map_mul (P : PMF β) (f : β → γ) (g : γ → ℝ≥0∞) :
    ∑' x, (P.map f) x * g x = ∑' y, P y * g (f y) := by
  rw [← PMF.bind_pure_comp, tsum_bind_mul]
  exact tsum_congr fun y => by rw [Function.comp_apply, tsum_pure_mul]

lemma tsum_mul_le_of_le (P : PMF β) {g : β → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, P x ≠ 0 → g x ≤ c) :
    ∑' x, P x * g x ≤ c := by
  calc ∑' x, P x * g x ≤ ∑' x, P x * c := ENNReal.tsum_le_tsum fun x => by
        by_cases hx : P x = 0
        · simp [hx]
        · exact mul_le_mul_right (h x hx) _
    _ = c := by rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

/-- Expectation of a two-valued function: `E[if E then A else B] ≤ p A + (1-p) B` when
`P(E) ≥ p` and `A ≤ B`. -/
lemma tsum_ite_le (P : PMF β) (E : Set β) [DecidablePred (· ∈ E)] {p A B : ℝ≥0∞}
    (hp : p ≤ P.toOuterMeasure E) (hAB : A ≤ B) :
    ∑' x, P x * (if x ∈ E then A else B) ≤ p * A + (1 - p) * B := by
  have hsplit : ∑' x, P x * (if x ∈ E then A else B) =
      P.toOuterMeasure E * A + P.toOuterMeasure Eᶜ * B := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ E <;> simp [hx, Set.indicator]
  have hc : P.toOuterMeasure Eᶜ = 1 - P.toOuterMeasure E := by
    rw [← PMF.toOuterMeasure_add_compl P E, ENNReal.add_sub_cancel_left]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [← PMF.toOuterMeasure_add_compl P E]; exact le_self_add)
  rw [hsplit, hc]
  have hq1 : P.toOuterMeasure E ≤ 1 := by
    rw [← PMF.toOuterMeasure_add_compl P E]; exact le_self_add
  -- `q A + (1-q) B ≤ p A + (1-p) B` for `p ≤ q ≤ 1`, `A ≤ B`
  set q := P.toOuterMeasure E
  have hsp : 1 - p = (q - p) + (1 - q) := by
    rw [(tsub_add_tsub_cancel hq1 hp).symm, add_comm]
  have hq' : q = p + (q - p) := (add_tsub_cancel_of_le hp).symm
  calc q * A + (1 - q) * B = (p + (q - p)) * A + (1 - q) * B := by rw [← hq']
    _ = p * A + (q - p) * A + (1 - q) * B := by ring
    _ ≤ p * A + (q - p) * B + (1 - q) * B := by gcongr
    _ = p * A + (1 - p) * B := by rw [hsp]; ring

/-! ### `run` of a composed tree -/

variable {Q : Type} {R : Q → Type} {σ α α' : Type}

theorem run_bind (I : Impl Q R σ) (f : α → OC Q R α') :
    ∀ (t : OC Q R α) (st : σ),
      run I (t.bind f) st = (run I t st).bind fun x => run I (f x.1) x.2
  | .ret a, st => by simp [OC.bind, run_ret, PMF.pure_bind]
  | .query q k, st => by
    simp only [OC.bind, run_query, PMF.bind_bind]
    congr 1; ext x : 1
    exact run_bind I f (k x.1) x.2

end Falcon

namespace Falcon

variable {Q : Type} {R : Q → Type} {σ α : Type}

/-- A state invariant preserved by every oracle call holds at the end of every run. -/
theorem run_support_inv (I : Impl Q R σ) (P : σ → Prop)
    (h : ∀ q st, P st → ∀ x ∈ (I q st).support, P x.2) :
    ∀ (t : OC Q R α) (st : σ), P st → ∀ y ∈ (run I t st).support, P y.2
  | .ret a, st, hst, y, hy => by
    simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hst
  | .query q k, st, hst, y, hy => by
    rw [run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact run_support_inv I P h (k x.1) x.2 (h q st hst x hx) y hy

end Falcon
