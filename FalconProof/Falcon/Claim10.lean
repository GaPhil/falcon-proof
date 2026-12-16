import FalconProof.Falcon.Spisis

/-!
# Claim 10: `G₄ → G₅`

`G₅` is `G₄` without the budget (`Thm2.game5`). The paper: "`G₅` differs from `G₄` only in that
it does not abort after `C_s` sampled preimages, and an abort makes `A` lose, so
`Pr[G₄ ⇒ 1] ≤ Pr[G₅ ⇒ 1]`." The two games agree until `G₄` aborts on the budget
(`implP_agree`), and in `G₄` the budget is exceeded only by that abort (`implP_budget`), after
which the event `EvB` does not hold.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq T] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
/-- With the budget, the repeat loop samples more than `C_s` preimages only by aborting. -/
lemma loopP_budget (Cs : ℕ) (cap : Bool) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), (st.ovr = false → st.cnt ≤ Cs) →
      ∀ x ∈ (loopP cap (S.trialP true Cs pk cs m) m ℓ st).support,
        x.2.ovr = false → x.2.cnt ≤ Cs
  | 0, st, hst, x, hx => by
    simp only [loopP, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
    cases cap
    · exact hst
    · simp
  | ℓ + 1, st, hst, x, hx => by
    rw [loopP_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have hy1 : y.2.ovr = false → y.2.cnt ≤ Cs := by
      unfold trialP at hy
      split_ifs at hy with hC
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
      · simp only [trialPCore, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
        obtain ⟨r, -, cv, -, rfl⟩ := hy
        rw [S.outP_cnt]; intro _; simp only [true_and, not_le] at hC; omega
    unfold contP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy1
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy1
      · exact loopP_budget Cs cap pk cs m ℓ _ hy1 x hx

omit [DecidableEq T] [DecidableEq C] in
/-- With the budget, a game samples more than `C_s` preimages only by aborting. -/
lemma implP_budget (Cs L : ℕ) (cap : Bool) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T), (st.ovr = false → st.cnt ≤ Cs) →
      ∀ x ∈ (S.implP true cap Cs L pk cs q st).support, x.2.ovr = false → x.2.cnt ≤ Cs := by
  intro q st hst x hx
  cases q with
  | sign m =>
    change x ∈ (S.signImplP true cap Cs L pk cs st m).support at hx
    unfold signImplP at hx
    split_ifs at hx
    · simp only [PMF.support_pure] at hx; subst hx; exact hst
    · exact S.loopP_budget Cs cap pk cs m L st hst x hx
  | hash y =>
    change x ∈ (hashImpl false hashLazy st y).support at hx
    obtain ⟨h1, h2, -⟩ := hashImpl_preserves false st y x hx
    rw [h1, h2]; exact hst

omit [DecidableEq T] [DecidableEq C] in
/-- **Claim 10.** `Pr[G₄ ⇒ 1] - Pr[G₅ ⇒ 1] ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ` for
`p = p_PreSmp,β`. `G₅` differs from `G₄` only in that it does not abort after `C_s` sampled
preimages, and an abort makes `A` lose, so `Pr[G₄ ⇒ 1] ≤ Pr[G₅ ⇒ 1]`. -/
theorem claim10 (A : Adversary PK M Salt C T) (Cs L Qs : ℕ) (hL : Cs < L) :
    (Thm2.game4 S A Cs L).toOuterMeasure {x | S.EvB x} ≤
      (Thm2.game5 S A L).toOuterMeasure {x | S.EvB x} + binomCdf S.pPreSmp Cs (Qs + 1) := by
  classical
  refine le_add_right ((S.gameP_le_add A true true false true Cs L 0 L _ _ S.EvB 0
    fun k _ t _ => ?_).trans_eq (add_zero _))
  have hinv := run_support_inv _ (fun st : St PK M Salt C T => st.ovr = false → st.cnt ≤ Cs)
    (S.implP_budget Cs L true k.2 (S.jSP k.2)) (withVer k.2 t) St.init (by simp [St.init])
  calc _ ≤ (run (S.implP true true Cs L k.2 (S.jSP k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | S.EvB (k.2, x) ∧ InBudget Cs x.2} :=
        PMF.toOuterMeasure_mono _ fun x ⟨hx, hsupp⟩ => by
          have ho : x.2.ovr = false := by
            have h := hx.2.2
            simp only [St.ok, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
            exact h.1
          exact ⟨hx, ho, hinv x hsupp ho⟩
    _ = (run (S.implP false true 0 L k.2 (S.jSP k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | S.EvB (k.2, x) ∧ InBudget Cs x.2} :=
        prob_alive_eq (S.implP_deadStable true true Cs L k.2 _ Cs)
          (S.implP_deadStable false true 0 L k.2 _ Cs) (S.implP_agree Cs 0 L hL true true k.2 _)
          (fun x => S.EvB (k.2, x)) _ _
    _ ≤ _ := (MeasureTheory.measure_mono fun x (hx : S.EvB (k.2, x) ∧ _) => hx.1).trans le_self_add

end Scheme

end Falcon
