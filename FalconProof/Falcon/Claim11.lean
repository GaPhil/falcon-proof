import FalconProof.Falcon.Claim10

/-!
# Claim 11: from `G₅` to `Q_s`-R-SPISIS

* `implC`, `redC`: the adversary `C` of Figure 10. A signing query takes the next target
  `(c_cnt, u_cnt, v_cnt)`, samples a salt `r`, programs `H(pk, r, m) := c_cnt` without a check
  and answers `(r, v_cnt)`; `C` outputs the first `cnt*` with `c* = c_cnt*` and
  `(s₁*, s₂*) ≠ (u_cnt*, v_cnt*)`.
* `simC`: the oracles of `C` with each target sampled when it is used; `tapeC_run_eq`: with
  `n ≥ Q_s` i.i.d. targets given up front, `C`'s oracles are `simC`.
* `run_G5_le_simC`: the simulation of `G₅` is perfect on the runs on which `G₅` does not abort.
  The accepted repetition of `G₅`'s repeat loop is distributed as a target; on a collision `G₅`
  aborts, so `A` cannot win there, while `C` programs over the old entry.
* `claim11_run`: if `A` wins, `C` wins (`InvC` is the invariant).
* `claim11`: `Pr[G₅ ⇒ 1] ≤ Adv^{Q_s-R-SPISIS}(C)`.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-! ### Simulation of one implementation by another -/

section Sim

open OC

variable {Q : Type} {R : Q → Type} {σ σ' α : Type}

/-- From a dead state, a function that vanishes on dead states has expectation zero. -/
lemma run_dead_zero (I : Impl Q R σ) (dead : σ → Prop)
    (hI : ∀ q st x, dead st → I q st x ≠ 0 → dead x.2) :
    ∀ (t : OC Q R α) (f : α × σ → ℝ≥0∞), (∀ x, dead x.2 → f x = 0) →
      ∀ st, dead st → ∑' x, run I t st x * f x = 0
  | .ret a, f, hf, st, hst => by rw [run_ret, tsum_pure_mul]; exact hf _ hst
  | .query q k, f, hf, st, hst => by
    rw [run_query, tsum_bind_mul]
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : I q st x = 0
    · rw [hx, zero_mul]
    · rw [run_dead_zero I dead hI (k x.1) f hf x.2 (hI q st x hst hx), mul_zero]

/-- **Simulation.** Let `Rel` relate the live states of `I` to states of `J`. If every oracle
call of `I` from a related state is dominated by the call of `J`, for functions that vanish on
dead states and are dominated on related states, then so is every run. -/
theorem run_sim_le (I : Impl Q R σ) (J : Impl Q R σ') (dead : σ → Prop) (Rel : σ → σ' → Prop)
    (hI : ∀ q st x, dead st → I q st x ≠ 0 → dead x.2)
    (hstep : ∀ q st st', Rel st st' → ∀ (g : R q × σ → ℝ≥0∞) (g' : R q × σ' → ℝ≥0∞),
      (∀ x, dead x.2 → g x = 0) → (∀ a s s', Rel s s' → g (a, s) ≤ g' (a, s')) →
        ∑' x, I q st x * g x ≤ ∑' y, J q st' y * g' y) :
    ∀ (t : OC Q R α) (f : α × σ → ℝ≥0∞) (f' : α × σ' → ℝ≥0∞), (∀ x, dead x.2 → f x = 0) →
      (∀ a s s', Rel s s' → f (a, s) ≤ f' (a, s')) →
      ∀ st st', Rel st st' → ∑' x, run I t st x * f x ≤ ∑' y, run J t st' y * f' y
  | .ret a, f, f', _, hff, st, st', h => by
    rw [run_ret, run_ret, tsum_pure_mul, tsum_pure_mul]; exact hff a st st' h
  | .query q k, f, f', hf, hff, st, st', h => by
    rw [run_query, run_query, tsum_bind_mul, tsum_bind_mul]
    exact hstep q st st' h _ _ (fun x hx => run_dead_zero I dead hI (k x.1) f hf x.2 hx)
      fun a s s' hs => run_sim_le I J dead Rel hI hstep (k a) f f' hf hff s s' hs

end Sim

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### The adversary `C` of Figure 10 -/

/-- `C`'s signing query with target `e = (c, (u, v))` and salt `r`: `cnt ← cnt + 1`, program
`H(pk, r, m) := c`, record `σ = (r, v)` in `Q` (Figure 10). -/
def progC (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (e : C × V) :
    St PK M Salt C T :=
  { st with
    tab := ((pk, r, m), e.1) :: st.tab
    cnt := st.cnt + 1
    prog := (pk, r, m) :: st.prog
    sgd := (m, (r, S.proj e.2)) :: st.sgd }

/-- **The oracles of `C` (Figure 10).** The state carries the targets not used yet. -/
def implC (pk : PK) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List (C × V)) := fun q sτ =>
  match q with
  | .sign m =>
    match sτ.2 with
    | [] => PMF.pure (default, sτ)
    | e :: τ' => (PMF.uniformOfFintype Salt).map fun r =>
        ((r, S.proj e.2), (S.progC pk m sτ.1 r e, τ'))
  | .hash x => (hashLazy (C := C) sτ.1 x).map fun y => (y.1, (y.2, sτ.2))

open Classical in
/-- **The adversary `C` of Figure 10.** It runs `A`, computes `c* = H(h, r*, m*)` and
`(s₁*, s₂*)`, and outputs the first `cnt*` with `c* = c_cnt*` and `(s₁*, s₂*) ≠ (u_cnt*, v_cnt*)`,
together with `(s₁*, s₂*)`. -/
def redC (A : Adversary PK M Salt C T) (pk : PK) (τ : List (C × V)) : PMF (ℕ × V) :=
  (A pk).bind fun t =>
    (run (S.implC pk) (withVer pk t) (St.init, τ)).map fun x =>
      (τ.findIdx fun e => decide (e.1 = x.1.2 ∧ e.2 ≠ S.comp pk x.1.2 x.1.1.2.2),
        S.comp pk x.1.2 x.1.1.2.2)

/-- `C`'s oracles with each target sampled when a signing query uses it. -/
def simC (pk : PK) : Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T) := fun q st =>
  match q with
  | .sign m => (S.target pk).bind fun e =>
      (PMF.uniformOfFintype Salt).map fun r => ((r, S.proj e.2), S.progC pk m st r e)
  | .hash x => hashLazy (C := C) st x

/-- **The targets given up front.** With `n ≥ Q_s` i.i.d. targets, `C`'s oracles are `simC`. -/
theorem tapeC_run_eq (pk : PK) {α : Type} :
    ∀ {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α},
      Bounded Qry.isSign qs qh t → ∀ (st : St PK M Salt C T) (n : ℕ), qs ≤ n →
        (listIID (S.target pk) n).bind (fun τ =>
          (run (S.implC pk) t (st, τ)).map fun x => (x.1, x.2.1)) =
        run (S.simC pk) t st := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a =>
    intro st n _
    simp [run_ret, PMF.pure_map, PMF.bind_const]
  | @queryA qs qh q k hq _ ih =>
    intro st n hn
    cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hC : ∀ (e : C × V) (τ' : List (C × V)),
          ((S.implC pk (Qry.sign m) (st, e :: τ')).bind fun y =>
            run (S.implC pk) (k y.1) y.2).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype Salt).bind fun r =>
            (run (S.implC pk) (k (r, S.proj e.2)) (S.progC pk m st r e, τ')).map
              fun x => (x.1, x.2.1) := by
        intro e τ'
        simp only [implC, PMF.bind_map, PMF.map_bind]
        rfl
      have hS : (S.simC pk (Qry.sign m) st).bind (fun y => run (S.simC pk) (k y.1) y.2) =
          (S.target pk).bind fun e => (PMF.uniformOfFintype Salt).bind fun r =>
            run (S.simC pk) (k (r, S.proj e.2)) (S.progC pk m st r e) := by
        simp only [simC, PMF.bind_bind, PMF.bind_map]
        rfl
      simp only [run_query]
      rw [listIID_succ_bind, hS]
      simp only [hC]
      refine congrArg _ (funext fun e => ?_)
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun r => ?_)
      exact ih _ _ n (by omega)
  | @queryB qs qh q k hq _ ih =>
    intro st n hn
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x =>
      simp only [run_query]
      change (listIID (S.target pk) n).bind (fun τ =>
          ((S.implC pk (Qry.hash x) (st, τ)).bind fun y =>
            run (S.implC pk) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
        (hashLazy st x).bind fun y => run (S.simC pk) (k y.1) y.2
      simp only [implC, PMF.bind_map, PMF.map_bind]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun y => ?_)
      exact ih y.1 y.2 n hn
  | mono _ hs hh ih =>
    intro st n hn
    exact ih st n (hs.trans hn)

/-! ### `C` simulates `G₅` -/

/-- A live state of `G₅` and a state of `C` that agree on the RO table, the signatures `Q` and
the programmed points (the preimage counters differ: `G₅` counts repetitions, `C` targets). -/
def RelC (st st' : St PK M Salt C T) : Prop :=
  st.ok = true ∧ st'.ok = true ∧ st.tab = st'.tab ∧ st.sgd = st'.sgd ∧ st.prog = st'.prog

lemma relC_progC (pk : PK) (m : M) {st st' : St PK M Salt C T} (h : RelC st st') (r : Salt)
    (cv : C × V) :
    RelC (({ st with tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1, prog := (pk, r, m) :: st.prog } :
      St PK M Salt C T).addSig m (r, S.proj cv.2))
      (S.progC pk m st' r cv) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, by simp [St.addSig, progC, h3], by simp [St.addSig, progC, h4],
    by simp [St.addSig, progC, h5]⟩

/-- **The repeat loop of `G₅` against `C`'s signing query.** The accepted repetition
`(r, (c, s))` of the loop is distributed as `r ← U` and a target `(c, s)`: each repetition is
accepted with probability `q = Pr[‖s‖₂ ≤ β]`, and then `(c, s)` has the law of a target
(`repeatUntil_mul`). On a collision `G₅` aborts. -/
theorem loopG5_le (pk : PK) (m : M) (st' : St PK M Salt C T)
    (g : (Salt × T) × St PK M Salt C T → ℝ≥0∞) (g' : (Salt × T) × St PK M Salt C T → ℝ≥0∞)
    (hg : ∀ x, x.2.ok = false → g x = 0) (hgg : ∀ a s s', RelC s s' → g (a, s) ≤ g' (a, s')) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), RelC st st' →
      ∑' x, loopP true (S.trialP false 0 pk (S.jSP pk) m) m ℓ st x * g x ≤
        ∑' y, S.simC pk (Qry.sign m) st' y * g' y
  | 0, st, _ => by
    rw [loopP, tsum_pure_mul, hg _ (by simp [St.ok])]; exact zero_le
  | ℓ + 1, st, h => by
    set Vs := ∑' y, S.simC pk (Qry.sign m) st' y * g' y
    set E : Set (C × V) := {cv | S.short cv.2 = true}
    set q := (S.jSP pk).toOuterMeasure E
    set G : Salt → C × V → ℝ≥0∞ := fun r e => g' ((r, S.proj e.2), S.progC pk m st' r e)
    have hV : Vs = ∑' r, (PMF.uniformOfFintype Salt) r * ∑' e, S.target pk e * G r e := by
      show (∑' y : (Salt × T) × St PK M Salt C T, ((S.target pk).bind fun e =>
        (PMF.uniformOfFintype Salt).map fun r => ((r, S.proj e.2), S.progC pk m st' r e)) y *
          g' y) = _
      rw [tsum_bind_mul]
      simp only [tsum_map_mul]
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun r => tsum_congr fun e => by simp only [G]; ring
    -- one repetition: accepted (`G`), collision (`0`) or rejected (at most `Vs`)
    have hW : ∀ r cv, ∑' x, contP true (S.trialP false 0 pk (S.jSP pk) m) m ℓ
        (S.outP pk m st r cv) x * g x ≤ if cv ∈ E then G r cv else Vs := by
      intro r cv
      unfold outP contP
      by_cases hs : S.short cv.2 = true
      · simp only [hs, ↓reduceIte, Set.mem_ofPred_eq, E]
        split
        · simp only [St.ok, Bool.not_true, Bool.and_false, Bool.false_and, ↓reduceIte,
            tsum_pure_mul]
          rw [hg _ (by simp [St.ok])]; exact zero_le
        · have hok : ({ st with tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1, prog := (pk, r, m) :: st.prog } :
              St PK M Salt C T).ok = true := h.1
          simp only [hok, Bool.true_eq_false, ↓reduceIte, tsum_pure_mul]
          exact hgg _ _ _ (S.relC_progC pk m h r cv)
      · have hok : ({ st with cnt := st.cnt + 1 } : St PK M Salt C T).ok = true := h.1
        simp only [hs, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, E, hok,
          Bool.true_eq_false]
        exact loopG5_le pk m st' g g' hg hgg ℓ _ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    -- the expectation over one sample `(c, s) ← jSP`
    have hcv : ∀ r, ∑' cv, S.jSP pk cv * (if cv ∈ E then G r cv else Vs) ≤
        q * ∑' e, S.target pk e * G r e + (1 - q) * Vs := by
      intro r
      have hsplit : ∀ cv, S.jSP pk cv * (if cv ∈ E then G r cv else Vs) =
          E.indicator (fun cv => S.jSP pk cv * G r cv) cv + Eᶜ.indicator (S.jSP pk) cv * Vs := by
        intro cv
        by_cases hc : cv ∈ E <;> simp [hc]
      have hE : ∀ cv, E.indicator (fun cv => S.jSP pk cv * G r cv) cv ≤
          q * (S.target pk cv * G r cv) := by
        intro cv
        by_cases hc : cv ∈ E
        · rw [Set.indicator_of_mem hc, ← repeatUntil_mul (S.jSP pk) E hc, mul_assoc]; rfl
        · simp [hc]
      have hc : (S.jSP pk).toOuterMeasure Eᶜ = 1 - q := by
        rw [← PMF.toOuterMeasure_add_compl (S.jSP pk) E]
        exact (ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top
          (toOuterMeasure_le_one _ E))).symm
      rw [tsum_congr hsplit, ENNReal.tsum_add, ENNReal.tsum_mul_right]
      refine add_le_add ((ENNReal.tsum_le_tsum hE).trans ENNReal.tsum_mul_left.le) (le_of_eq ?_)
      rw [← PMF.toOuterMeasure_apply, hc]
    rw [loopP_succ, tsum_bind_mul]
    simp only [trialP, Bool.false_eq_true, false_and, ↓reduceIte, trialPCore, tsum_bind_mul,
      tsum_map_mul]
    calc ∑' r, (PMF.uniformOfFintype Salt) r * ∑' cv, S.jSP pk cv *
          ∑' x, contP true (S.trialP false 0 pk (S.jSP pk) m) m ℓ (S.outP pk m st r cv) x * g x
        ≤ ∑' r, (PMF.uniformOfFintype Salt) r *
            (q * ∑' e, S.target pk e * G r e + (1 - q) * Vs) :=
          ENNReal.tsum_le_tsum fun r => mul_le_mul_right ((ENNReal.tsum_le_tsum fun cv =>
            mul_le_mul_right (hW r cv) _).trans (hcv r)) _
      _ = q * Vs + (1 - q) * Vs := by
          rw [tsum_pmf_mul_add, hV]
          congr 1
          calc ∑' r, (PMF.uniformOfFintype Salt) r * (q * ∑' e, S.target pk e * G r e)
              = ∑' r, q * ((PMF.uniformOfFintype Salt) r * ∑' e, S.target pk e * G r e) :=
                tsum_congr fun r => mul_left_comm _ _ _
            _ = _ := ENNReal.tsum_mul_left
      _ = Vs := by rw [← add_mul, add_tsub_cancel_of_le (toOuterMeasure_le_one _ E), one_mul]

lemma hashLazy_relC_le (st st' : St PK M Salt C T) (h : RelC st st') (x : PK × Salt × M)
    (g g' : C × St PK M Salt C T → ℝ≥0∞) (hgg : ∀ a s s', RelC s s' → g (a, s) ≤ g' (a, s')) :
    ∑' y, hashLazy st x y * g y ≤ ∑' y, hashLazy st' x y * g' y := by
  unfold hashLazy
  rw [h.2.2.1]
  split
  · rw [tsum_pure_mul, tsum_pure_mul]; exact hgg _ _ _ h
  · rw [tsum_map_mul, tsum_map_mul]
    refine ENNReal.tsum_le_tsum fun c => mul_le_mul_right (hgg _ _ _ ?_) _
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, h2, by simp [h3], h4, h5⟩

/-- **`C` simulates `G₅` on the runs on which `G₅` does not abort.** -/
theorem run_G5_le_simC (pk : PK) (L : ℕ) {α : Type} (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α)
    (f f' : α × St PK M Salt C T → ℝ≥0∞) (hf : ∀ x, x.2.ok = false → f x = 0)
    (hff : ∀ a s s', RelC s s' → f (a, s) ≤ f' (a, s')) (st st' : St PK M Salt C T)
    (h : RelC st st') :
    ∑' x, run (S.implP false true 0 L pk (S.jSP pk)) t st x * f x ≤
      ∑' y, run (S.simC pk) t st' y * f' y := by
  refine run_sim_le _ _ (fun st => st.ok = false) RelC
    (fun q st x hst hx => (S.implP_flagLe false true 0 L pk _ q st x hx).ok_false hst)
    (fun q st st' h g g' hg hgg => ?_) t f f' hf hff st st' h
  cases q with
  | sign m =>
    change ∑' x, S.signImplP false true 0 L pk (S.jSP pk) st m x * g x ≤ _
    unfold signImplP
    rw [if_neg (by simp [h.1])]
    exact S.loopG5_le pk m st' g g' hg hgg L st h
  | hash x =>
    change ∑' y, hashImpl false hashLazy st x y * g y ≤ ∑' y, hashLazy st' x y * g' y
    unfold hashImpl
    rw [if_neg (by simp [h.1])]
    exact hashLazy_relC_le st st' h x g g' hgg

/-! ### If `A` wins, `C` wins -/

/-- Invariant of `C`: enough targets remain for `qs` signing queries, the remaining targets are
among the given ones, and every programmed point holds some target `e` (its value is `e.1` and
the recorded signature uses `e.2`). -/
def InvC (τ₀ : List (C × V)) (qs : ℕ) (sτ : St PK M Salt C T × List (C × V)) : Prop :=
  qs ≤ sτ.2.length ∧ (∀ e ∈ sτ.2, e ∈ τ₀) ∧
    ∀ p ∈ sτ.1.prog, ∃ e ∈ τ₀, List.lookup p sτ.1.tab = some e.1 ∧
      (p.2.2, (p.2.1, S.proj e.2)) ∈ sτ.1.sgd

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] [Inhabited T] [DecidableEq T] in
lemma lookup_cons_of_ne {p k : PK × Salt × M} {v : C} {tab : List ((PK × Salt × M) × C)}
    (hne : p ≠ k) : List.lookup p ((k, v) :: tab) = List.lookup p tab := by
  rw [List.lookup_cons, beq_false_of_ne hne]

/-- The invariant holds at the end of every bounded run of `C`. -/
theorem invC_run (pk : PK) (τ₀ : List (C × V)) {α : Type} :
    ∀ {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α},
      Bounded Qry.isSign qs qh t → ∀ (sτ : St PK M Salt C T × List (C × V)),
        S.InvC τ₀ qs sτ → ∀ y ∈ (run (S.implC pk) t sτ).support, S.InvC τ₀ 0 y.2 := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a =>
    intro sτ h y hy
    simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact ⟨Nat.zero_le _, h.2.1, h.2.2⟩
  | @queryA qs qh q k hq _ ih =>
    intro sτ h y hy
    rw [run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    refine ih z.1 z.2 ?_ y hy
    cases q with
    | hash _ => simp [Qry.isSign] at hq
    | sign m =>
      obtain ⟨hlen, htape, hprog⟩ := h
      obtain ⟨st, τ⟩ := sτ
      rcases τ with _ | ⟨e, τ'⟩
      · simp at hlen
      change z ∈ ((PMF.uniformOfFintype Salt).map fun r =>
        ((r, S.proj e.2), (S.progC pk m st r e, τ'))).support at hz
      rw [PMF.support_map] at hz
      obtain ⟨r, -, rfl⟩ := hz
      refine ⟨by simpa using hlen, fun e' he' => htape e' (List.mem_cons_of_mem _ he'), ?_⟩
      intro p hp
      have he : e ∈ τ₀ := htape e List.mem_cons_self
      by_cases hpe : p = (pk, r, m)
      · subst hpe
        exact ⟨e, he, by simp [progC], by simp [progC]⟩
      · have hp' : p ∈ st.prog := by
          simpa [progC, hpe] using hp
        obtain ⟨e', he', hl, hs⟩ := hprog p hp'
        exact ⟨e', he', by simp only [progC]; rw [lookup_cons_of_ne hpe]; exact hl,
          List.mem_cons_of_mem _ hs⟩
  | @queryB qs qh q k hq _ ih =>
    intro sτ h y hy
    rw [run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    refine ih z.1 z.2 ?_ y hy
    cases q with
    | sign _ => simp [Qry.isSign] at hq
    | hash x =>
      obtain ⟨hlen, htape, hprog⟩ := h
      change z ∈ ((hashLazy (C := C) sτ.1 x).map fun y => (y.1, (y.2, sτ.2))).support at hz
      rw [PMF.support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨hlen, htape, ?_⟩
      unfold hashLazy at hw
      split at hw
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw; subst hw; exact hprog
      · rename_i hl
        simp only [PMF.support_map, Set.mem_image] at hw
        obtain ⟨c, -, rfl⟩ := hw
        intro p hp
        obtain ⟨e, he, hlook, hs⟩ := hprog p hp
        have hne : p ≠ x := by rintro rfl; rw [hl] at hlook; cases hlook
        exact ⟨e, he, by rw [lookup_cons_of_ne hne]; exact hlook, hs⟩
  | mono _ hs _ ih =>
    intro sτ h y hy
    exact ih sτ ⟨by have := h.1; omega, h.2.1, h.2.2⟩ y hy

open Classical in
/-- **If `A` wins, `C` wins.** The forgery's RO point was programmed with some target `e`, so
`c* = c_e`; since `(m*, (r*, s₂*)) ∉ Q` while `(m*, (r*, v_e)) ∈ Q`, the preimage
`(s₁*, s₂*)` differs from `(u_e, v_e)`, and `C` finds an index. -/
theorem claim11_run (pk : PK) {Qs QH : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)}
    (ht : Bounded Qry.isSign Qs QH t) (τ₀ : List (C × V)) (hτ : τ₀.length = Qs) :
    (run (S.implC pk) (withVer pk t) (St.init, τ₀)).toOuterMeasure
        {x | S.EvB (pk, (x.1, x.2.1))} ≤
      (run (S.implC pk) (withVer pk t) (St.init, τ₀)).toOuterMeasure
        {x | S.SpisisWin (pk, τ₀, (τ₀.findIdx fun e =>
          decide (e.1 = x.1.2 ∧ e.2 ≠ S.comp pk x.1.2 x.1.1.2.2), S.comp pk x.1.2 x.1.1.2.2))} := by
  classical
  refine PMF.toOuterMeasure_mono _ fun x ⟨⟨hwin, hprog, _hok⟩, hsupp⟩ => ?_
  rw [withVer, run_bind, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨y, hy, hx⟩ := hsupp
  rw [run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨z, hz, hx⟩ := hx
  simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  have hinv := S.invC_run pk τ₀ ht (St.init, τ₀)
    ⟨by rw [hτ], fun e he => he, by simp [St.init]⟩ y hy
  -- the final hash query
  obtain ⟨w, hw, rfl⟩ : ∃ w ∈ (hashLazy (C := C) y.2.1 (pk, y.1.2.1, y.1.1)).support,
      z = (w.1, (w.2, y.2.2)) := by
    change z ∈ ((hashLazy (C := C) y.2.1 (pk, y.1.2.1, y.1.1)).map
      fun w => (w.1, (w.2, y.2.2))).support at hz
    rw [PMF.support_map] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    exact ⟨w, hw, hwz.symm⟩
  -- the forgery's RO point was programmed with some target `e`
  have hprog' : fpt (pk, ((y.1, w.1), w.2)) ∈ y.2.1.prog := by
    unfold hashLazy at hw
    split at hw
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hw; subst hw; exact hprog
    · simp only [PMF.support_map, Set.mem_image] at hw
      obtain ⟨c, -, rfl⟩ := hw; exact hprog
  obtain ⟨-, -, hP⟩ := hinv
  obtain ⟨e, he, hlook, hsig⟩ := hP _ hprog'
  have hw' : w = (e.1, y.2.1) := by
    unfold hashLazy at hw
    simp only [fpt] at hlook
    rw [hlook] at hw
    simpa using hw
  subst hw'
  -- `(m*, (r*, s₂*)) ∉ Q` while `(m*, (r*, v_e)) ∈ Q`, so `s* ≠ e.2`
  obtain ⟨hshort, hfresh⟩ := hwin
  set sstar := S.comp pk e.1 y.1.2.2
  have hne : e.2 ≠ sstar := by
    intro h
    apply hfresh
    have : S.proj e.2 = y.1.2.2 := by rw [h]; exact S.proj_comp _ _ _
    simpa [fpt, this] using hsig
  have hex : ∃ e' ∈ τ₀, decide (e'.1 = e.1 ∧ e'.2 ≠ sstar) = true := ⟨e, he, by simp [hne]⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hP' := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hP'
  refine ⟨hlt, ?_, hshort, fun h => hP'.2 h.symm⟩
  exact (S.f_comp _ _ _).trans hP'.1.symm

open Classical in
/-- **Claim 11.** `Pr[G₅ ⇒ 1] ≤ Adv^{Q_s-R-SPISIS}(C)` for the adversary `C` of Figure 10. -/
theorem claim11 (A : Adversary PK M Salt C T) (L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    (Thm2.game5 S A L).toOuterMeasure {x | S.EvB x} ≤ S.advSPISIS Qs (S.redC A) := by
  classical
  simp only [Thm2.game5, gameP, advSPISIS, spisisGame, redC, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_map_apply]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  -- the event as a function of the final state
  have hev : ∀ (P : PMF (((M × Salt × T) × C) × St PK M Salt C T)),
      P.toOuterMeasure {x | S.EvB (k.2, x)} =
        ∑' x, P x * (if S.EvB (k.2, x) then 1 else 0) := fun P => by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    by_cases h : S.EvB (k.2, x) <;> simp [h, Set.indicator]
  have hsim : ∀ t, (A k.2) t ≠ 0 →
      (run (S.implP false true 0 L k.2 (S.jSP k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | S.EvB (k.2, x)} ≤
        ∑' τ, (listIID (S.target k.2) Qs) τ *
          (run (S.implC k.2) (withVer k.2 t) (St.init, τ)).toOuterMeasure
            {x | S.EvB (k.2, (x.1, x.2.1))} := by
    intro t ht
    have h := S.run_G5_le_simC k.2 L (withVer k.2 t)
      (fun x => if S.EvB (k.2, x) then 1 else 0) (fun x => if S.EvB (k.2, x) then 1 else 0)
      (fun x hx => by simp [EvB, hx])
      (fun a s s' hs => by
        refine le_of_eq ?_
        obtain ⟨h1, h2, h3, h4, h5⟩ := hs
        simp [EvB, SufWin, fpt, h1, h2, h4, h5])
      St.init St.init ⟨rfl, rfl, rfl, rfl, rfl⟩
    calc _ = _ := hev _
      _ ≤ _ := h
      _ = (run (S.simC k.2) (withVer k.2 t) St.init).toOuterMeasure {x | S.EvB (k.2, x)} :=
          (hev _).symm
      _ = _ := by
          rw [← S.tapeC_run_eq k.2 (bounded_withVer k.2 (hA k.2 t ht)) St.init Qs le_rfl,
            PMF.toOuterMeasure_bind_apply]
          simp only [PMF.toOuterMeasure_map_apply]
          rfl
  calc ∑' t, (A k.2) t *
        (run (S.implP false true 0 L k.2 (S.jSP k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | S.EvB (k.2, x)}
      ≤ ∑' t, (A k.2) t * ∑' τ, (listIID (S.target k.2) Qs) τ *
          (run (S.implC k.2) (withVer k.2 t) (St.init, τ)).toOuterMeasure
            {x | S.EvB (k.2, (x.1, x.2.1))} := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        by_cases ht : (A k.2) t = 0
        · simp [ht]
        exact mul_le_mul_right (hsim t ht) _
    _ ≤ ∑' t, (A k.2) t * ∑' τ, (listIID (S.target k.2) Qs) τ *
          (run (S.implC k.2) (withVer k.2 t) (St.init, τ)).toOuterMeasure
            {x | S.SpisisWin (k.2, τ, (τ.findIdx fun e =>
              decide (e.1 = x.1.2 ∧ e.2 ≠ S.comp k.2 x.1.2 x.1.1.2.2),
                S.comp k.2 x.1.2 x.1.1.2.2))} := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        by_cases ht : (A k.2) t = 0
        · simp [ht]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun τ => ?_) _
        by_cases hτ : (listIID (S.target k.2) Qs) τ = 0
        · simp [hτ]
        refine mul_le_mul_right ?_ _
        exact S.claim11_run k.2 (hA k.2 t ht) τ
          (length_of_mem_listIID ((PMF.mem_support_iff _ _).2 hτ))
    _ = _ := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun τ => tsum_congr fun t => by rw [mul_left_comm]; rfl

end Scheme

end Falcon
