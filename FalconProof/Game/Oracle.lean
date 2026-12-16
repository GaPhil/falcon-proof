import FalconProof.Renyi.PMF

/-!
# Oracle computations and code-based games

An adversary is a (possibly infinitely branching) tree of oracle queries `OC Q R α`: at each
node it issues a query `q : Q` and continues with the answer `r : R q`. A randomised
adversary is a distribution over such trees (its random coins chosen up front).

A game supplies a stateful, probabilistic oracle implementation `I : Impl Q R σ` and runs the
tree, `run I t st : PMF (α × σ)`.

Two generic tools, each proved once by induction over the query tree:

* `prob_run_le` (**probability potential**): bounds the probability of ending in a set of
  states via a budget-indexed potential. Used for the binomial bounds (Claims 1, 8) and the
  salt-collision bound (Claim 2).
* `prob_run_le_add_dead` (**identical until dead**): if two implementations agree on all
  transitions into "alive" states, they differ by at most the probability of dying.
-/

open scoped ENNReal
open MeasureTheory

noncomputable section

namespace Falcon

/-- Oracle computations: query trees over the query type `Q` with answer types `R q`. -/
inductive OC (Q : Type) (R : Q → Type) (α : Type) : Type
  | ret : α → OC Q R α
  | query (q : Q) (k : R q → OC Q R α) : OC Q R α

namespace OC

variable {Q : Type} {R : Q → Type} {α : Type}

/-- Query bounds: at most `qs` queries `q` with `isA q` and `qh` queries with `¬ isA q`
along every path (used with `isA` = "is a signing query"). -/
inductive Bounded (isA : Q → Bool) : ℕ → ℕ → OC Q R α → Prop
  | ret (qs qh : ℕ) (a : α) : Bounded isA qs qh (ret a)
  | queryA {qs qh : ℕ} (q : Q) (k : R q → OC Q R α) (hq : isA q = true)
      (h : ∀ r, Bounded isA qs qh (k r)) : Bounded isA (qs + 1) qh (query q k)
  | queryB {qs qh : ℕ} (q : Q) (k : R q → OC Q R α) (hq : isA q = false)
      (h : ∀ r, Bounded isA qs qh (k r)) : Bounded isA qs (qh + 1) (query q k)
  | mono {qs qh qs' qh' : ℕ} {t : OC Q R α} (h : Bounded isA qs qh t) (hs : qs ≤ qs')
      (hh : qh ≤ qh') : Bounded isA qs' qh' t

/-- Append a continuation (monadic bind on query trees). -/
def bind {β : Type} : OC Q R α → (α → OC Q R β) → OC Q R β
  | ret a, f => f a
  | query q k, f => query q fun r => bind (k r) f

end OC

open OC

/-- A stateful probabilistic oracle implementation. -/
abbrev Impl (Q : Type) (R : Q → Type) (σ : Type) := (q : Q) → σ → PMF (R q × σ)

variable {Q : Type} {R : Q → Type} {σ α : Type}

/-- Run a query tree against an oracle implementation. -/
def run (I : Impl Q R σ) : OC Q R α → σ → PMF (α × σ)
  | ret a, st => PMF.pure (a, st)
  | query q k, st => (I q st).bind fun x => run I (k x.1) x.2

@[simp] lemma run_ret (I : Impl Q R σ) (a : α) (st : σ) : run I (ret a) st = PMF.pure (a, st) :=
  rfl

lemma run_query (I : Impl Q R σ) (q : Q) (k : R q → OC Q R α) (st : σ) :
    run I (query q k) st = (I q st).bind fun x => run I (k x.1) x.2 := rfl

/-! ### Probability potential -/

/-- **Probability potential lemma.** Bounds the probability that a bounded run ends in a
state satisfying `E`, via a budget-indexed potential `Ψ qs qh st`. -/
theorem prob_run_le (isA : Q → Bool) (J : Impl Q R σ) (E : σ → Prop)
    (Ψ : ℕ → ℕ → σ → ℝ≥0∞)
    (hmono : ∀ qs qh qs' qh' st, qs ≤ qs' → qh ≤ qh' → Ψ qs qh st ≤ Ψ qs' qh' st)
    (hleaf : ∀ qs qh st, E st → 1 ≤ Ψ qs qh st)
    (hA : ∀ q st qs qh, isA q = true → ∑' x, J q st x * Ψ qs qh x.2 ≤ Ψ (qs + 1) qh st)
    (hB : ∀ q st qs qh, isA q = false → ∑' x, J q st x * Ψ qs qh x.2 ≤ Ψ qs (qh + 1) st) :
    ∀ {qs qh : ℕ} {t : OC Q R α}, Bounded isA qs qh t →
      ∀ st, (run J t st).toOuterMeasure {x | E x.2} ≤ Ψ qs qh st := by
  intro qs qh t hb
  induction hb with
  | ret qs qh x =>
    intro st
    rw [run_ret, PMF.toOuterMeasure_pure_apply]
    split_ifs with h
    · exact hleaf qs qh st h
    · exact zero_le
  | @queryA qs qh q k hq _ ih =>
    intro st
    rw [run_query, PMF.toOuterMeasure_bind_apply]
    calc ∑' x : R q × σ, J q st x * (run J (k x.1) x.2).toOuterMeasure {y | E y.2}
        ≤ ∑' x : R q × σ, J q st x * Ψ qs qh x.2 :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x.1 x.2) (J q st x)
      _ ≤ _ := hA q st qs qh hq
  | @queryB qs qh q k hq _ ih =>
    intro st
    rw [run_query, PMF.toOuterMeasure_bind_apply]
    calc ∑' x : R q × σ, J q st x * (run J (k x.1) x.2).toOuterMeasure {y | E y.2}
        ≤ ∑' x : R q × σ, J q st x * Ψ qs qh x.2 :=
          ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x.1 x.2) (J q st x)
      _ ≤ _ := hB q st qs qh hq
  | mono _ hs hh ih =>
    intro st
    exact (ih st).trans (hmono _ _ _ _ st hs hh)

/-! ### Identical until dead -/

section Coupling

variable (I J : Impl Q R σ) (alive : σ → Prop)

/-- Dead states stay dead under `I`. -/
def DeadStable (I : Impl Q R σ) (alive : σ → Prop) : Prop :=
  ∀ q st x, ¬ alive st → I q st x ≠ 0 → ¬ alive x.2

/-- A run started in a dead state never ends alive. -/
theorem prob_alive_of_dead {I : Impl Q R σ} {alive : σ → Prop} (hI : DeadStable I alive) :
    ∀ (t : OC Q R α) (st : σ), ¬ alive st → (run I t st).toOuterMeasure {x | alive x.2} = 0
  | ret x, st, h => by simp [PMF.toOuterMeasure_pure_apply, h]
  | query q k, st, h => by
    rw [run_query, PMF.toOuterMeasure_bind_apply]
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : I q st x = 0
    · simp [hx]
    · simp [prob_alive_of_dead hI (k x.1) x.2 (hI q st x h hx)]

/-- **Identical until dead.** If dead states are stable under both implementations and the
implementations agree on every transition from an alive state into an alive state, then for
any event `E`, `Pr_I[E ∧ alive] = Pr_J[E ∧ alive]`. -/
theorem prob_alive_eq {I J : Impl Q R σ} {alive : σ → Prop} (hI : DeadStable I alive)
    (hJ : DeadStable J alive)
    (hagree : ∀ q st x, alive st → alive x.2 → I q st x = J q st x) (E : α × σ → Prop) :
    ∀ (t : OC Q R α) (st : σ),
      (run I t st).toOuterMeasure {x | E x ∧ alive x.2} =
        (run J t st).toOuterMeasure {x | E x ∧ alive x.2}
  | ret x, st => rfl
  | query q k, st => by
    by_cases hst : alive st
    · rw [run_query, run_query, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
      refine tsum_congr fun x => ?_
      by_cases hx : alive x.2
      · rw [hagree q st x hst hx, prob_alive_eq hI hJ hagree E (k x.1) x.2]
      · have h0 : ∀ K : Impl Q R σ, DeadStable K alive →
            (run K (k x.1) x.2).toOuterMeasure {x | E x ∧ alive x.2} = 0 := fun K hK =>
          le_antisymm ((measure_mono fun y (hy : y ∈ {x | E x ∧ alive x.2}) => hy.2).trans
            (prob_alive_of_dead hK (k x.1) x.2 hx).le) (zero_le)
        rw [h0 I hI, h0 J hJ, mul_zero, mul_zero]
    · have h0 : ∀ K : Impl Q R σ, DeadStable K alive →
          (run K (query q k) st).toOuterMeasure {x | E x ∧ alive x.2} = 0 := fun K hK =>
        le_antisymm ((measure_mono fun y (hy : y ∈ {x | E x ∧ alive x.2}) => hy.2).trans
          (prob_alive_of_dead hK (query q k) st hst).le) (zero_le)
      rw [h0 I hI, h0 J hJ]

/-- `P(A) + P(Aᶜ) = 1` for a `PMF`. -/
lemma PMF.toOuterMeasure_add_compl {β : Type} (P : PMF β) (A : Set β) :
    P.toOuterMeasure A + P.toOuterMeasure Aᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← P.tsum_coe]
  exact tsum_congr fun x => Set.indicator_self_add_compl_apply A P x

/-- `P(E) ≤ 1` for a `PMF`. -/
lemma toOuterMeasure_le_one {β : Type} (P : PMF β) (E : Set β) : P.toOuterMeasure E ≤ 1 := by
  rw [← PMF.toOuterMeasure_add_compl P E]; exact le_self_add

/-- **Identical until dead, bound form.** `Pr_I[E] ≤ Pr_J[E ∧ alive] + Pr_J[¬ alive]`. -/
theorem prob_run_le_add_dead {I J : Impl Q R σ} {alive : σ → Prop} (hI : DeadStable I alive)
    (hJ : DeadStable J alive)
    (hagree : ∀ q st x, alive st → alive x.2 → I q st x = J q st x) (E : α × σ → Prop)
    (t : OC Q R α) (st : σ) :
    (run I t st).toOuterMeasure {x | E x} ≤
      (run J t st).toOuterMeasure {x | E x ∧ alive x.2} +
        (run J t st).toOuterMeasure {x | ¬ alive x.2} := by
  have hsplit : (run I t st).toOuterMeasure {x | E x} ≤
      (run I t st).toOuterMeasure {x | E x ∧ alive x.2} +
        (run I t st).toOuterMeasure {x | ¬ alive x.2} :=
    (measure_mono fun y (hy : y ∈ {x | E x}) => by
      by_cases h : alive y.2
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr h).trans (measure_union_le _ _)
  have halive := prob_alive_eq hI hJ hagree (fun _ => True) t st
  simp only [true_and] at halive
  have hdead : (run I t st).toOuterMeasure {x | ¬ alive x.2} =
      (run J t st).toOuterMeasure {x | ¬ alive x.2} := by
    have h1 := PMF.toOuterMeasure_add_compl (run I t st) {x | alive x.2}
    have h2 := PMF.toOuterMeasure_add_compl (run J t st) {x | alive x.2}
    rw [halive] at h1
    have hne : (run J t st).toOuterMeasure {x | alive x.2} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (by rw [← h2]; exact le_self_add)
    exact (ENNReal.add_right_inj hne).1 (h1.trans h2.symm)
  rw [prob_alive_eq hI hJ hagree E t st, hdead] at hsplit
  exact hsplit

end Coupling

end Falcon
