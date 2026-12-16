import FalconProof.Falcon.ProgHops

/-!
# The game `t-R-SPISIS` (Figure 5)

* `repeatUntil P E`: the output of `repeat x ← P until x ∈ E`, i.e. `P` conditioned on `E`.
* `target`: the R-SPISIS target distribution `repeat c ← U(R_q); (u, v) ← D_{Λ_c} until
  ‖(u, v)‖₂ ≤ β`.
* `spisisGame`, `SpisisWin`, `advSPISIS`: the game, its winning condition and the advantage.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

section Repeat

variable {X : Type}

/-- `repeat x ← P until x ∈ E`: `P` conditioned on `E`. If `P(E) = 0` the loop does not
terminate; the definition then returns `P`, which is never used. -/
def repeatUntil (P : PMF X) (E : Set X) : PMF X :=
  if h : P.toOuterMeasure E = 0 then P else
    PMF.normalize (E.indicator P) (by rwa [← PMF.toOuterMeasure_apply])
      (P.tsum_coe_indicator_ne_top E)

/-- An element of `E` is sampled by `P` with probability `P(E)` times its probability under the
loop. -/
lemma repeatUntil_mul (P : PMF X) (E : Set X) {x : X} (hx : x ∈ E) :
    P.toOuterMeasure E * repeatUntil P E x = P x := by
  by_cases h : P.toOuterMeasure E = 0
  · have : P x = 0 := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_eq_zero] at h
      simpa [Set.indicator_of_mem hx] using h x
    rw [h, zero_mul, this]
  · rw [repeatUntil, dif_neg h, PMF.normalize_apply, Set.indicator_of_mem hx,
      ← PMF.toOuterMeasure_apply, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h
        (ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one P E)), mul_one]

end Repeat

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- The R-SPISIS target distribution: `repeat c ← U(R_q); (u, v) ← D_{Λ_c} until
‖(u, v)‖₂ ≤ β` (Figure 5). -/
def target (pk : PK) : PMF (C × V) := repeatUntil (S.jSP pk) {cv | S.short cv.2 = true}

/-- **The game `t-R-SPISIS_{q,α,s,β}` (Definition 10, Figure 5).** `(·, h) ← TpdGen`, `t` targets
`(c_i, (u_i, v_i)) ← target`, and the adversary outputs `(j, (u, v))`. -/
def spisisGame (N : ℕ) (B : PK → List (C × V) → PMF (ℕ × V)) :
    PMF (PK × List (C × V) × (ℕ × V)) :=
  S.gen.bind fun k => (listIID (S.target k.2) N).bind fun τ =>
    (B k.2 τ).map fun o => (k.2, τ, o)

/-- The winning condition: `u + h·v = c_j`, `‖(u, v)‖₂ ≤ β` and `(u, v) ≠ (u_j, v_j)`. -/
def SpisisWin (y : PK × List (C × V) × (ℕ × V)) : Prop :=
  ∃ h : y.2.2.1 < y.2.1.length, S.f y.1 y.2.2.2 = (y.2.1[y.2.2.1]).1 ∧
    S.short y.2.2.2 = true ∧ y.2.2.2 ≠ (y.2.1[y.2.2.1]).2

/-- `Adv^{t-R-SPISIS}(B)`. -/
def advSPISIS (N : ℕ) (B : PK → List (C × V) → PMF (ℕ × V)) : ℝ≥0∞ :=
  (S.spisisGame N B).toOuterMeasure {y | S.SpisisWin y}

end Scheme

end Falcon
