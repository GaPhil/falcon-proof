import FalconProof.Falcon.Theorem2

/-!
# The uncapped signing loop

The paper's signing oracle repeats `r ← {0,1}^k; c := H(h, r, m); s ← PreSmp(B, s, (c, 0))`
until `‖s‖₂ ≤ β`, with no bound on the number of repetitions. The games of `Scheme.lean` and
`Prog.lean` cap the loop at `L` repetitions. This file relates the capped games to the loop
without a cap.

* **The reduction does not depend on the cap.** `redB_eq`, `limsup_redB` and `game_false_eq`
  (in `Claim6.lean`) show that for every `L > C_s` the reduction `redB A Cs L` and the games
  `G₂`–`G₅` of Theorem 1 equal their values at `L = C_s + 1`; `theorem1_ufcma`, `remark1` and
  `theorem2_sufcma` use them to state the bounds with the single `B := redB A Cs (Cs + 1)`. The
  games `G₃` and `G₄` of Theorem 2 do not depend on the cap `L > C_s` either (`game3_eq`,
  `game4_eq`).
* **The capped games converge.** With `p = p_PreSmp,β`, every repetition succeeds with
  probability at least `p`, so a signing query needs more than `L` repetitions with probability
  at most `(1 - p)^L`, and the games with caps `L ≤ L'` differ only on this event. For an
  adversary making at most `Q_s` signing queries, the probabilities of every event in the two
  games differ by at most `Q_s (1 - p)^L` (`ufcma_prob_le`, `game2_prob_le`). If `p > 0`, the
  probabilities converge as `L` tends to infinity, and the limit is within `Q_s (1 - p)^L` of
  the value at cap `L` (`ufcma_tendsto`, `game2_tendsto`, `advUF_tendsto`,
  `advUFstar_tendsto`, `advSUF_tendsto`).
* **The games with the uncapped loop** (`ufcmaLim`, `Thm2.game2Lim`) are the pointwise limits of
  the capped games. For `p > 0` the pointwise limits sum to `1`, and the probability of every
  event under them is the limit of its probabilities in the capped games (`ufcmaLim_prob`,
  `game2Lim_prob`). In particular `advUFlim A`, `advUFstarLim A` and `advSUFlim A` are the
  advantages in `ufcmaLim A`.

The comparison of the capped games uses `ApproxLe P Q ε` (`E_P[g] ≤ E_Q[g] + ε` for every
`g : β → [0, 1]`), which composes along `bind` (`ApproxLe.bind`, `ApproxLe.bind_cont`) and along
the run of a query tree (`approxLe_run`, a hybrid argument over the signing queries).
-/

open scoped ENNReal
open Filter Topology

noncomputable section

namespace Falcon

/-! ### Domination of distributions up to `ε` -/

section Approx

variable {β γ : Type}

/-- `P` is dominated by `Q` up to `ε`: `E_P[g] ≤ E_Q[g] + ε` for every `g : β → [0, 1]`. If
this holds in both directions, the total variation distance of `P` and `Q` is at most `ε`. -/
def ApproxLe (P Q : PMF β) (ε : ℝ≥0∞) : Prop :=
  ∀ g : β → ℝ≥0∞, (∀ x, g x ≤ 1) → ∑' x, P x * g x ≤ ∑' x, Q x * g x + ε

lemma tsum_mul_le_one (P : PMF β) {g : β → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    ∑' x, P x * g x ≤ 1 :=
  tsum_mul_le_of_le P fun x _ => hg x

lemma ApproxLe.refl (P : PMF β) : ApproxLe P P 0 := fun _ _ => by simp

lemma ApproxLe.mono {P Q : PMF β} {ε δ : ℝ≥0∞} (h : ApproxLe P Q ε) (hle : ε ≤ δ) :
    ApproxLe P Q δ :=
  fun g hg => (h g hg).trans (by gcongr)

lemma ApproxLe.of_one_le (P Q : PMF β) {ε : ℝ≥0∞} (h : 1 ≤ ε) : ApproxLe P Q ε :=
  fun _ hg => (tsum_mul_le_one P hg).trans (h.trans le_add_self)

lemma ApproxLe.prob {P Q : PMF β} {ε : ℝ≥0∞} (h : ApproxLe P Q ε) (E : Set β) :
    P.toOuterMeasure E ≤ Q.toOuterMeasure E + ε := by
  classical
  have hP : ∀ R : PMF β, R.toOuterMeasure E = ∑' x, R x * E.indicator 1 x := fun R => by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun x => by by_cases hx : x ∈ E <;> simp [hx]
  rw [hP, hP]
  exact h _ fun x => by by_cases hx : x ∈ E <;> simp [hx]

lemma ApproxLe.bind {P Q : PMF β} {k k' : β → PMF γ} {ε δ : ℝ≥0∞} (hP : ApproxLe P Q ε)
    (hk : ∀ x, ApproxLe (k x) (k' x) δ) : ApproxLe (P.bind k) (Q.bind k') (ε + δ) := by
  intro g hg
  rw [tsum_bind_mul, tsum_bind_mul]
  calc ∑' y, P y * ∑' x, k y x * g x ≤ ∑' y, P y * (∑' x, k' y x * g x + δ) :=
        ENNReal.tsum_le_tsum fun y => by gcongr; exact hk y g hg
    _ = ∑' y, P y * ∑' x, k' y x * g x + δ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]
    _ ≤ (∑' y, Q y * ∑' x, k' y x * g x + ε) + δ := by
        gcongr; exact hP _ fun y => tsum_mul_le_one _ hg
    _ = _ := add_assoc _ _ _

/-- Binding the same distribution with continuations that are close on its support. -/
lemma ApproxLe.bind_left (P : PMF β) {k k' : β → PMF γ} {δ : ℝ≥0∞}
    (hk : ∀ x, P x ≠ 0 → ApproxLe (k x) (k' x) δ) : ApproxLe (P.bind k) (P.bind k') δ := by
  intro g hg
  rw [tsum_bind_mul, tsum_bind_mul]
  calc ∑' y, P y * ∑' x, k y x * g x ≤ ∑' y, P y * (∑' x, k' y x * g x + δ) :=
        ENNReal.tsum_le_tsum fun y => by
          by_cases hy : P y = 0
          · simp [hy]
          · gcongr; exact hk y hy g hg
    _ = ∑' y, P y * ∑' x, k' y x * g x + δ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

lemma ApproxLe.map {P Q : PMF β} {ε : ℝ≥0∞} (h : ApproxLe P Q ε) (f : β → γ) :
    ApproxLe (P.map f) (Q.map f) ε := by
  intro g hg
  rw [tsum_map_mul, tsum_map_mul]
  exact h _ fun x => hg (f x)

/-- **One repetition of a loop.** If the two continuations agree except on the event `cont`
(the loop continues), on which they are `δ`-close, and `cont` has probability at most `q`, the
results are `q δ`-close. -/
lemma ApproxLe.bind_cont (P : PMF β) {k k' : β → PMF γ} (cont : β → Prop) {q δ : ℝ≥0∞}
    (hsame : ∀ y, ¬ cont y → k y = k' y) (hcont : ∀ y, cont y → ApproxLe (k y) (k' y) δ)
    (hP : P.toOuterMeasure {y | cont y} ≤ q) : ApproxLe (P.bind k) (P.bind k') (q * δ) := by
  classical
  intro g hg
  rw [tsum_bind_mul, tsum_bind_mul]
  calc ∑' y, P y * ∑' x, k y x * g x
      ≤ ∑' y, P y * (∑' x, k' y x * g x + {y | cont y}.indicator (fun _ => δ) y) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        gcongr
        by_cases hy : cont y
        · simpa [hy] using hcont y hy g hg
        · simp [hy, hsame y hy]
    _ = ∑' y, P y * ∑' x, k' y x * g x + P.toOuterMeasure {y | cont y} * δ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
        congr 1
        refine tsum_congr fun y => ?_
        by_cases hy : cont y <;> simp [hy]
    _ ≤ _ := by gcongr

/-- `P(B) ≤ 1 - p` if `P(Bᶜ) ≥ p`. -/
lemma prob_le_one_sub (P : PMF β) (B : Set β) {p : ℝ≥0∞} (h : p ≤ P.toOuterMeasure Bᶜ) :
    P.toOuterMeasure B ≤ 1 - p := by
  have h1 := PMF.toOuterMeasure_add_compl P B
  have hne : P.toOuterMeasure Bᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← h1]; exact le_add_self)
  rw [ENNReal.eq_sub_of_add_eq hne h1]
  exact tsub_le_tsub_left h 1

end Approx

/-! ### Runs with close signing oracles -/

section Run

variable {Q : Type} {R : Q → Type} {σ α : Type}

/-- **Hybrid argument.** If two implementations agree on the queries with `isA q = false` and
are `ε`-close on the others, the runs of a tree with at most `qs` queries `isA` are
`qs ε`-close. -/
theorem approxLe_run (isA : Q → Bool) (I J : Impl Q R σ) {ε : ℝ≥0∞}
    (hA : ∀ q st, isA q = true → ApproxLe (I q st) (J q st) ε)
    (hB : ∀ q st, isA q = false → I q st = J q st) :
    ∀ {qs qh : ℕ} {t : OC Q R α}, OC.Bounded isA qs qh t →
      ∀ st, ApproxLe (run I t st) (run J t st) (qs * ε) := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a => intro st; exact (ApproxLe.refl _).mono zero_le
  | @queryA qs qh q k hq _ ih =>
    intro st
    rw [run_query, run_query]
    refine ((hA q st hq).bind fun x => ih x.1 x.2).mono (le_of_eq ?_)
    push_cast
    ring
  | @queryB qs qh q k hq _ ih =>
    intro st
    rw [run_query, run_query, hB q st hq]
    exact ((ApproxLe.refl (J q st)).bind fun x : R q × σ => ih x.1 x.2).mono (by simp)
  | mono _ hs hh ih =>
    intro st
    exact (ih st).mono (by gcongr)

end Run

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq C] in
/-- With the budget, a repetition of `G₃`–`G₄` that does not abort starts below the budget and
increments the preimage counter. -/
lemma trialP_true_alive (Cs : ℕ) (pk : PK) (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T) :
    ∀ y ∈ (S.trialP true Cs pk cs m st).support, y.2.ok = true →
      st.cnt < Cs ∧ y.2.cnt = st.cnt + 1 := by
  intro y hy hok
  unfold trialP at hy
  split_ifs at hy with hC
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp [St.ok] at hok
  · refine ⟨by simp only [true_and, not_le] at hC; exact hC, ?_⟩
    unfold trialPCore at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨cv, -, rfl⟩ := hr
    unfold outP
    split_ifs
    · split <;> rfl
    · rfl

omit [DecidableEq C] in
lemma loopP_budget_succ (cap : Bool) (Cs : ℕ) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), Cs < ℓ + 1 + st.cnt →
      loopP cap (S.trialP true Cs pk cs m) m (ℓ + 1) st =
        loopP cap (S.trialP true Cs pk cs m) m (ℓ + 2) st := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro st h
    rw [loopP, loopP]
    refine PMF.bind_congr_support _ fun y hy => ?_
    by_cases hok : y.2.ok = false
    · simp [hok]
    · have hok' : y.2.ok = true := by simpa using hok
      have := S.trialP_true_alive Cs pk cs m st y hy hok'
      omega
  | succ ℓ ih =>
    intro st h
    rw [loopP, loopP]
    refine PMF.bind_congr_support _ fun y hy => ?_
    by_cases hok : y.2.ok = false
    · simp [hok]
    · have hok' : y.2.ok = true := by simpa using hok
      obtain ⟨-, hcnt⟩ := S.trialP_true_alive Cs pk cs m st y hy hok'
      simp only [hok]
      rcases y with ⟨_ | σ, st'⟩
      · exact ih st' (by simp only at hcnt; omega)
      · rfl

omit [DecidableEq C] in
/-- **The games `G₃` and `G₄` of Theorem 2 do not depend on the cap `L > C_s`.** -/
theorem gameP_budget_eq (A : Adversary PK M Salt C T) (cap : Bool) (Cs : ℕ)
    (cs : SK → PK → PMF (C × V)) {L : ℕ} (hL : Cs < L) :
    S.gameP A true cap Cs L cs = S.gameP A true cap Cs (Cs + 1) cs := by
  have hloop : ∀ pk cs' m (st : St PK M Salt C T),
      loopP cap (S.trialP true Cs pk cs' m) m L st =
        loopP cap (S.trialP true Cs pk cs' m) m (Cs + 1) st := by
    intro pk cs' m st
    obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
    have hℓ : Cs ≤ ℓ := by omega
    induction ℓ, hℓ using Nat.le_induction with
    | base => rfl
    | succ ℓ hℓ ih =>
      rw [← ih (by omega)]
      exact (S.loopP_budget_succ cap Cs pk cs' m ℓ st (by omega)).symm
  have himpl : ∀ pk cs', S.implP (M := M) true cap Cs L pk cs' =
      S.implP true cap Cs (Cs + 1) pk cs' := by
    intro pk cs'
    funext q st
    cases q with
    | sign m =>
      change S.signImplP true cap Cs L pk cs' st m = S.signImplP true cap Cs (Cs + 1) pk cs' st m
      unfold signImplP
      split_ifs
      · rfl
      · exact hloop pk cs' m st
    | hash x => rfl
  simp only [gameP, himpl]

omit [DecidableEq C] in
theorem game3_eq (A : Adversary PK M Salt C T) (Cs : ℕ) {L : ℕ} (hL : Cs < L) :
    Thm2.game3 S A Cs L = Thm2.game3 S A Cs (Cs + 1) :=
  S.gameP_budget_eq A true Cs _ hL

omit [DecidableEq C] in
theorem game4_eq (A : Adversary PK M Salt C T) (Cs : ℕ) {L : ℕ} (hL : Cs < L) :
    Thm2.game4 S A Cs L = Thm2.game4 S A Cs (Cs + 1) :=
  S.gameP_budget_eq A true Cs _ hL

end Scheme

/-! ### Limits of sequences that are Cauchy at a known rate -/

section Seq

/-- A sequence with `a L' ≤ a L + c L` and `a L ≤ a L' + c L` for `L ≤ L'`, where `c L` tends to
`0`, converges, and its limit is within `c L` of `a L`. -/
theorem tendsto_of_approx {a c : ℕ → ℝ≥0∞} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ L L', L ≤ L' → a L' ≤ a L + c L ∧ a L ≤ a L' + c L) :
    Tendsto a atTop (𝓝 (limsup a atTop)) ∧
      ∀ L, limsup a atTop ≤ a L + c L ∧ a L ≤ limsup a atTop + c L := by
  have hsup : ∀ L, limsup a atTop ≤ a L + c L := fun L =>
    limsup_le_of_le (h := eventually_atTop.2 ⟨L, fun L' hL' => (h L L' hL').1⟩)
  have hinf : ∀ L, a L - c L ≤ liminf a atTop := fun L =>
    le_liminf_of_le (h := eventually_atTop.2 ⟨L, fun L' hL' =>
      tsub_le_iff_right.2 (h L L' hL').2⟩)
  have hle : limsup a atTop ≤ liminf a atTop := by
    have hlim : Tendsto (fun L => liminf a atTop + 2 * c L) atTop
        (𝓝 (liminf a atTop + 2 * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hc (Or.inr ENNReal.ofNat_ne_top))
    rw [mul_zero, add_zero] at hlim
    refine ge_of_tendsto' hlim fun L => ?_
    calc limsup a atTop ≤ a L + c L := hsup L
      _ ≤ (a L - c L) + c L + c L := by gcongr; exact le_tsub_add
      _ ≤ liminf a atTop + c L + c L := by gcongr; exact hinf L
      _ = liminf a atTop + 2 * c L := by ring
  refine ⟨tendsto_of_le_liminf_of_limsup_le hle le_rfl, fun L => ⟨hsup L, ?_⟩⟩
  exact tsub_le_iff_right.1 ((hinf L).trans liminf_le_limsup)

/-- `Q_s (1 - p)^L` tends to `0` for `p > 0`. -/
lemma tendsto_mul_pow_one_sub {p : ℝ≥0∞} (hp0 : 0 < p) (Qs : ℕ) :
    Tendsto (fun L : ℕ => (Qs : ℝ≥0∞) * (1 - p) ^ L) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.const_mul (a := (Qs : ℝ≥0∞))
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0.ne')) (Or.inr (by simp))
  rwa [mul_zero] at h

end Seq

/-! ### Limits of sequences of distributions -/

section PMFLim

variable {β : Type}

/-- The pointwise limit superior of a sequence of distributions, as a distribution if its
values sum to `1` (and `P 0` otherwise). Under `ApproxSeq` it is the limit
(`pmfLim_prob`). -/
def pmfLim (P : ℕ → PMF β) : PMF β := by
  classical
  exact if h : HasSum (fun x => limsup (fun L => P L x) atTop) 1 then (⟨_, h⟩ : PMF β) else P 0

lemma pmfLim_apply {P : ℕ → PMF β} (h : HasSum (fun x => limsup (fun L => P L x) atTop) 1)
    (x : β) : pmfLim P x = limsup (fun L => P L x) atTop := by
  have e : pmfLim P = (⟨_, h⟩ : PMF β) := dite_eq_left h
  rw [e]
  rfl

/-- The distributions `P L` are Cauchy at rate `c`. -/
def ApproxSeq (P : ℕ → PMF β) (c : ℕ → ℝ≥0∞) : Prop :=
  ∀ L L', L ≤ L' → ApproxLe (P L) (P L') (c L) ∧ ApproxLe (P L') (P L) (c L)

variable {P : ℕ → PMF β} {c : ℕ → ℝ≥0∞}

theorem ApproxSeq.tendsto (hP : ApproxSeq P c) (hc : Tendsto c atTop (𝓝 0)) (E : Set β) :
    Tendsto (fun L => (P L).toOuterMeasure E) atTop
        (𝓝 (limsup (fun L => (P L).toOuterMeasure E) atTop)) ∧
      ∀ L, limsup (fun L => (P L).toOuterMeasure E) atTop ≤ (P L).toOuterMeasure E + c L ∧
        (P L).toOuterMeasure E ≤ limsup (fun L => (P L).toOuterMeasure E) atTop + c L :=
  tendsto_of_approx hc fun L L' hL => ⟨((hP L L' hL).2.prob E), ((hP L L' hL).1.prob E)⟩

lemma tsum_mul_indicator_finset (Q : PMF β) (F : Finset β) (E : Set β) :
    ∑' x, Q x * ((↑F ∩ E : Set β).indicator 1 x) = ∑ x ∈ F, E.indicator Q x := by
  classical
  rw [tsum_eq_sum (s := F) fun x hx => by simp [Set.indicator, hx]]
  refine Finset.sum_congr rfl fun x hx => ?_
  by_cases hE : x ∈ E <;> simp [Set.indicator, hx, hE]

/-- **The limit distribution.** If the `P L` are Cauchy at a rate tending to `0`, `pmfLim P` is
their limit: the probability of every event under `pmfLim P` is the limit of its
probabilities under `P L`. -/
theorem pmfLim_prob (hP : ApproxSeq P c) (hc : Tendsto c atTop (𝓝 0)) (E : Set β) :
    (pmfLim P).toOuterMeasure E = limsup (fun L => (P L).toOuterMeasure E) atTop := by
  classical
  set μ : β → ℝ≥0∞ := fun x => limsup (fun L => P L x) atTop with hμ
  -- pointwise convergence
  have hpt : ∀ x, Tendsto (fun L => P L x) atTop (𝓝 (μ x)) := fun x => by
    have := (hP.tendsto hc {x}).1
    simp only [PMF.toOuterMeasure_apply_singleton] at this
    exact this
  -- the finite sums `∑_{x ∈ F ∩ E} P L x` converge
  have hfin : ∀ (E : Set β) (F : Finset β), Tendsto (fun L => ∑ x ∈ F, E.indicator (P L) x)
      atTop (𝓝 (∑ x ∈ F, E.indicator μ x)) := fun E F =>
    tendsto_finsetSum _ fun x _ => by
      by_cases hx : x ∈ E
      · simp only [Set.indicator, hx, ↓reduceIte]; exact hpt x
      · simp only [Set.indicator, hx, ↓reduceIte]; exact tendsto_const_nhds
  have key : ∀ E : Set β, ∑' x, E.indicator μ x = limsup (fun L => (P L).toOuterMeasure E) atTop :=
    by
    intro E
    obtain ⟨hlim, -⟩ := hP.tendsto hc E
    refine le_antisymm ?_ ?_
    · refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
      refine le_of_tendsto_of_tendsto' (hfin E F) hlim fun L => ?_
      rw [PMF.toOuterMeasure_apply]
      exact ENNReal.sum_le_tsum F
    · have hb : ∀ L, (P L).toOuterMeasure E ≤ ∑' x, E.indicator μ x + c L := by
        intro L
        rw [PMF.toOuterMeasure_apply]
        refine ENNReal.summable.tsum_le_of_sum_le fun F => ?_
        have hs : ∀ L', L ≤ L' → ∑ x ∈ F, E.indicator (P L) x ≤
            ∑ x ∈ F, E.indicator (P L') x + c L := by
          intro L' hL'
          have := (hP L L' hL').1 ((↑F ∩ E : Set β).indicator 1) fun x => by
            by_cases hx : x ∈ (↑F ∩ E : Set β) <;> simp [hx]
          rwa [tsum_mul_indicator_finset, tsum_mul_indicator_finset] at this
        calc ∑ x ∈ F, E.indicator (P L) x ≤ ∑ x ∈ F, E.indicator μ x + c L :=
              ge_of_tendsto ((hfin E F).add_const (c L)) (eventually_atTop.2 ⟨L, hs⟩)
          _ ≤ ∑' x, E.indicator μ x + c L := by gcongr; exact ENNReal.sum_le_tsum F
      have hlim' : Tendsto (fun L => ∑' x, E.indicator μ x + c L) atTop
          (𝓝 (∑' x, E.indicator μ x + 0)) := tendsto_const_nhds.add hc
      rw [add_zero] at hlim'
      exact le_of_tendsto_of_tendsto' hlim hlim' hb
  have hsum : HasSum μ 1 := by
    have h1 := key Set.univ
    simp only [Set.indicator_univ] at h1
    have : (fun L => (P L).toOuterMeasure Set.univ) = fun _ => (1 : ℝ≥0∞) := by
      funext L; exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    rw [this, limsup_const] at h1
    exact (ENNReal.summable.hasSum_iff).2 h1
  rw [PMF.toOuterMeasure_apply, ← key E]
  exact tsum_congr fun x => by simp only [Set.indicator, pmfLim_apply hsum, hμ]

end PMFLim

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

/-! ### The signing loops with caps `L ≤ L'` -/

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
/-- **The ghost-mode loop.** If every repetition fails with probability at most `q`, the loops
with caps `L, L' ≥ n` are `qⁿ`-close: they differ only if the first `n` repetitions fail. -/
theorem signLoop_true_approx (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) {q : ℝ≥0∞} (htr : ∀ st, (tr st).toOuterMeasure {y | y.1 = none} ≤ q) :
    ∀ (n L L' : ℕ) (st : St PK M Salt C T), n ≤ L → n ≤ L' →
      ApproxLe (Scheme.signLoop true tr m L st) (Scheme.signLoop true tr m L' st) (q ^ n) := by
  intro n
  induction n with
  | zero => intro L L' st _ _; exact ApproxLe.of_one_le _ _ (by simp)
  | succ n ih =>
    intro L L' st hL hL'
    obtain ⟨L, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    obtain ⟨L', rfl⟩ : ∃ l, L' = l + 1 := ⟨L' - 1, by omega⟩
    rw [Scheme.signLoop, Scheme.signLoop, pow_succ']
    refine ApproxLe.bind_cont _ (fun y => y.1 = none) (fun y hy => ?_) (fun y hy => ?_) (htr st)
    · rcases y with ⟨_ | σ, st'⟩
      · exact absurd rfl hy
      · simp
    · rcases y with ⟨_ | σ, st'⟩
      · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
        exact ih L L' st' (by omega) (by omega)
      · simp at hy

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
/-- **The loop of `G₂`–`G₅`.** If every repetition continues the loop (fails without abort) with
probability at most `q`, the loops with caps `L, L' ≥ n` are `qⁿ`-close. -/
theorem loopP_approx (cap : Bool)
    (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T)) (m : M) {q : ℝ≥0∞}
    (htr : ∀ st, (tr st).toOuterMeasure {y | y.2.ok = true ∧ y.1 = none} ≤ q) :
    ∀ (n L L' : ℕ) (st : St PK M Salt C T), n ≤ L → n ≤ L' →
      ApproxLe (loopP cap tr m L st) (loopP cap tr m L' st) (q ^ n) := by
  intro n
  induction n with
  | zero => intro L L' st _ _; exact ApproxLe.of_one_le _ _ (by simp)
  | succ n ih =>
    intro L L' st hL hL'
    obtain ⟨L, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    obtain ⟨L', rfl⟩ : ∃ l, L' = l + 1 := ⟨L' - 1, by omega⟩
    rw [loopP, loopP, pow_succ']
    refine ApproxLe.bind_cont _ (fun y => y.2.ok = true ∧ y.1 = none) (fun y hy => ?_)
      (fun y hy => ?_) (htr st)
    · by_cases hok : y.2.ok = false
      · simp [hok]
      · have hok' : y.2.ok = true := by simpa using hok
        rcases y with ⟨_ | σ, st'⟩
        · exact absurd ⟨hok', rfl⟩ hy
        · simp [hok]
    · obtain ⟨hok, hn⟩ := hy
      rcases y with ⟨_ | σ, st'⟩
      · simp only at hok
        simp only [hok, Bool.true_eq_false, ↓reduceIte]
        exact ih L L' st' (by omega) (by omega)
      · simp at hn

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq T] [DecidableEq C] in
/-- A ghost-mode repetition fails with probability at most `1 - p`. -/
lemma trialCore_true_none_le (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) {p : ℝ≥0∞}
    (hpre : ∀ c, p ≤ (pre c).toOuterMeasure {s | S.short s = true})
    (hcs : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) :
    (S.trialCore true pre pk cs m st).toOuterMeasure {y | y.1 = none} ≤ 1 - p := by
  refine prob_le_one_sub _ _ ?_
  rw [trialCore, PMF.toOuterMeasure_bind_apply]
  calc p = ∑' r, (PMF.uniformOfFintype Salt) r * p := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun r => by
        gcongr
        split
        · simp only [↓reduceIte, PMF.toOuterMeasure_map_apply]
          refine (hpre _).trans ((pre _).toOuterMeasure.mono fun s hs => ?_)
          have hs' : S.short s = true := hs
          simp [hs']
        · rw [PMF.toOuterMeasure_map_apply]
          refine hcs.trans (cs.toOuterMeasure.mono fun cv hcv => ?_)
          have hcv' : S.short cv.2 = true := hcv
          simp [trialOut, hcv']

omit [DecidableEq T] [DecidableEq C] in
/-- A repetition of `G₂` continues the loop with probability at most `1 - p`. -/
lemma trialPCore_cont_le (pk : PK) (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T)
    {p : ℝ≥0∞} (hcs : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) :
    (S.trialP false 0 pk cs m st).toOuterMeasure {y | y.2.ok = true ∧ y.1 = none} ≤ 1 - p := by
  refine prob_le_one_sub _ _ ?_
  simp only [trialP, Bool.false_eq_true, false_and, ↓reduceIte, trialPCore,
    PMF.toOuterMeasure_bind_apply]
  calc p = ∑' r, (PMF.uniformOfFintype Salt) r * p := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun r => by
        gcongr
        rw [PMF.toOuterMeasure_map_apply]
        refine hcs.trans (cs.toOuterMeasure.mono fun cv hcv => ?_)
        have hcv' : S.short cv.2 = true := hcv
        simp only [Set.mem_preimage, Set.mem_compl_iff, outP, hcv', ↓reduceIte]
        split <;> simp [St.ok]

omit [DecidableEq T] in
/-- **The real games with caps `L, L' ≥ n` are `Q_s (1 - p)ⁿ`-close**, for an adversary with
at most `Q_s` signing queries and `p = p_PreSmp,β`. -/
theorem ufcma_approx (A : Adversary PK M Salt C T) (Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (n L L' : ℕ) (hL : n ≤ L) (hL' : n ≤ L') :
    ApproxLe (S.ufcma A L) (S.ufcma A L') (Qs * (1 - S.pPreSmp) ^ n) := by
  unfold ufcma game
  refine ApproxLe.bind_left _ fun k hk => ApproxLe.bind_left _ fun t ht => ApproxLe.map ?_ _
  have hp := S.pPreSmp_le k hk
  refine approxLe_run Qry.isSign _ _ (fun q st hq => ?_) (fun q st hq => ?_)
    (bounded_withVer k.2 (hA k.2 t ht)) St.init
  · cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      change ApproxLe (S.signImpl true 0 L _ k.2 _ st m) (S.signImpl true 0 L' _ k.2 _ st m) _
      simp only [signImpl, Bool.true_eq_false, false_and, ↓reduceIte]
      refine signLoop_true_approx _ m (fun st' => ?_) n L L' st hL hL'
      simp only [trial, ↓reduceIte]
      exact S.trialCore_true_none_le _ k.2 _ m st' hp (S.csReal_short_ge k.1 k.2 hp)
  · cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x => rfl

omit [DecidableEq T] in
/-- The games `G₂` of Theorem 2 with caps `L, L' ≥ n` are `Q_s (1 - p)ⁿ`-close. -/
theorem game2_approx (A : Adversary PK M Salt C T) (Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (n L L' : ℕ) (hL : n ≤ L) (hL' : n ≤ L') :
    ApproxLe (Thm2.game2 S A L) (Thm2.game2 S A L') (Qs * (1 - S.pPreSmp) ^ n) := by
  unfold Thm2.game2 gameP
  refine ApproxLe.bind_left _ fun k hk => ApproxLe.bind_left _ fun t ht => ApproxLe.map ?_ _
  have hp := S.pPreSmp_le k hk
  refine approxLe_run Qry.isSign _ _ (fun q st hq => ?_) (fun q st hq => ?_)
    (bounded_withVer k.2 (hA k.2 t ht)) St.init
  · cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      change ApproxLe (S.signImplP false false 0 L k.2 _ st m)
        (S.signImplP false false 0 L' k.2 _ st m) _
      unfold signImplP
      split_ifs
      · exact (ApproxLe.refl _).mono zero_le
      · exact loopP_approx false _ m (fun st' => S.trialPCore_cont_le k.2 _ m st'
          (S.csReal_short_ge k.1 k.2 hp)) n L L' st hL hL'
  · cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x => rfl

/-! ### Convergence of the capped games -/

section Lim

variable {Qs QH : ℕ} {A : Adversary PK M Salt C T}

omit [DecidableEq T] in
theorem ufcma_approxSeq (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    ApproxSeq (S.ufcma A) fun L => (Qs : ℝ≥0∞) * (1 - S.pPreSmp) ^ L := fun L L' hL =>
  ⟨S.ufcma_approx A Qs QH hA L L L' le_rfl hL, S.ufcma_approx A Qs QH hA L L' L hL le_rfl⟩

omit [DecidableEq T] in
theorem game2_approxSeq (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    ApproxSeq (Thm2.game2 S A) fun L => (Qs : ℝ≥0∞) * (1 - S.pPreSmp) ^ L := fun L L' hL =>
  ⟨S.game2_approx A Qs QH hA L L L' le_rfl hL, S.game2_approx A Qs QH hA L L' L hL le_rfl⟩

omit [DecidableEq T] in
/-- **The real games with caps `L ≤ L'` differ by at most `Q_s (1 - p)^L`** on every event,
`p = p_PreSmp,β`: a signing query needs more than `L` repetitions with probability at most
`(1 - p)^L`. -/
theorem ufcma_prob_le (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (E : Set (Outcome PK M Salt C T)) {L L' : ℕ} (hL : L ≤ L') :
    absDiff ((S.ufcma A L).toOuterMeasure E) ((S.ufcma A L').toOuterMeasure E) ≤
      Qs * (1 - S.pPreSmp) ^ L :=
  absDiff_le_iff.2 ⟨((S.ufcma_approxSeq hA) L L' hL).1.prob E,
    ((S.ufcma_approxSeq hA) L L' hL).2.prob E⟩

omit [DecidableEq T] in
/-- The games `G₂` of Theorem 2 with caps `L ≤ L'` differ by at most `Q_s (1 - p)^L`. -/
theorem game2_prob_le (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (E : Set (Outcome PK M Salt C T)) {L L' : ℕ} (hL : L ≤ L') :
    absDiff ((Thm2.game2 S A L).toOuterMeasure E) ((Thm2.game2 S A L').toOuterMeasure E) ≤
      Qs * (1 - S.pPreSmp) ^ L :=
  absDiff_le_iff.2 ⟨((S.game2_approxSeq hA) L L' hL).1.prob E,
    ((S.game2_approxSeq hA) L L' hL).2.prob E⟩

omit [DecidableEq T] in
/-- **The probability of every event in the real game converges as the cap tends to infinity**,
if `p = p_PreSmp,β > 0`, and the limit is within `Q_s (1 - p)^L` of the value at cap `L`. -/
theorem ufcma_tendsto (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) (E : Set (Outcome PK M Salt C T)) :
    Tendsto (fun L => (S.ufcma A L).toOuterMeasure E) atTop
        (𝓝 (limsup (fun L => (S.ufcma A L).toOuterMeasure E) atTop)) ∧
      ∀ L, absDiff (limsup (fun L => (S.ufcma A L).toOuterMeasure E) atTop)
        ((S.ufcma A L).toOuterMeasure E) ≤ Qs * (1 - S.pPreSmp) ^ L := by
  obtain ⟨h1, h2⟩ := (S.ufcma_approxSeq hA).tendsto (tendsto_mul_pow_one_sub hp0 Qs) E
  exact ⟨h1, fun L => absDiff_le_iff.2 (h2 L)⟩

omit [DecidableEq T] in
/-- The probability of every event in `G₂` of Theorem 2 converges as the cap tends to
infinity. -/
theorem game2_tendsto (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) (E : Set (Outcome PK M Salt C T)) :
    Tendsto (fun L => (Thm2.game2 S A L).toOuterMeasure E) atTop
        (𝓝 (limsup (fun L => (Thm2.game2 S A L).toOuterMeasure E) atTop)) ∧
      ∀ L, absDiff (limsup (fun L => (Thm2.game2 S A L).toOuterMeasure E) atTop)
        ((Thm2.game2 S A L).toOuterMeasure E) ≤ Qs * (1 - S.pPreSmp) ^ L := by
  obtain ⟨h1, h2⟩ := (S.game2_approxSeq hA).tendsto (tendsto_mul_pow_one_sub hp0 Qs) E
  exact ⟨h1, fun L => absDiff_le_iff.2 (h2 L)⟩

/-- **The UF-CMA game with the uncapped signing loop** (the game `G₀` of Theorems 1 and 2): the
limit of the games with cap `L` as `L` tends to infinity (`ufcmaLim_prob`). -/
def ufcmaLim (A : Adversary PK M Salt C T) : PMF (Outcome PK M Salt C T) :=
  pmfLim (S.ufcma A)

/-- **The game `G₂` of Theorem 2 with the uncapped signing loop.** -/
def Thm2.game2Lim (A : Adversary PK M Salt C T) : PMF (Outcome PK M Salt C T) :=
  pmfLim (Thm2.game2 S A)

omit [DecidableEq T] in
/-- The probability of every event in the uncapped game is the limit of its probabilities in
the capped games. -/
theorem ufcmaLim_prob (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) (E : Set (Outcome PK M Salt C T)) :
    (S.ufcmaLim A).toOuterMeasure E = limsup (fun L => (S.ufcma A L).toOuterMeasure E) atTop :=
  pmfLim_prob (S.ufcma_approxSeq hA) (tendsto_mul_pow_one_sub hp0 Qs) E

omit [DecidableEq T] in
theorem game2Lim_prob (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) (E : Set (Outcome PK M Salt C T)) :
    (Thm2.game2Lim S A).toOuterMeasure E =
      limsup (fun L => (Thm2.game2 S A L).toOuterMeasure E) atTop :=
  pmfLim_prob (S.game2_approxSeq hA) (tendsto_mul_pow_one_sub hp0 Qs) E

omit [DecidableEq T] in
/-- **`Adv^{UF-CMA}` with cap `L` converges to `advUFlim`**, which is the advantage in the
uncapped game, at rate `Q_s (1 - p)^L`. -/
theorem advUF_tendsto (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) :
    Tendsto (S.advUF A) atTop (𝓝 (S.advUFlim A)) ∧
      (∀ L, absDiff (S.advUFlim A) (S.advUF A L) ≤ Qs * (1 - S.pPreSmp) ^ L) ∧
      S.advUFlim A = (S.ufcmaLim A).toOuterMeasure {x | S.Win x} :=
  ⟨(S.ufcma_tendsto hA hp0 _).1, (S.ufcma_tendsto hA hp0 _).2,
    (S.ufcmaLim_prob hA hp0 _).symm⟩

omit [DecidableEq T] in
/-- `Adv^{UF-CMA⋆}` with cap `L` converges to `advUFstarLim`, the advantage in the uncapped
game. -/
theorem advUFstar_tendsto (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) :
    Tendsto (S.advUFstar A) atTop (𝓝 (S.advUFstarLim A)) ∧
      (∀ L, absDiff (S.advUFstarLim A) (S.advUFstar A L) ≤ Qs * (1 - S.pPreSmp) ^ L) ∧
      S.advUFstarLim A = (S.ufcmaLim A).toOuterMeasure {x | S.WinUFstar x} :=
  ⟨(S.ufcma_tendsto hA hp0 _).1, (S.ufcma_tendsto hA hp0 _).2,
    (S.ufcmaLim_prob hA hp0 _).symm⟩

/-- `Adv^{SUF-CMA}` with cap `L` converges to `advSUFlim`, the advantage in the uncapped
game. -/
theorem advSUF_tendsto (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp0 : 0 < S.pPreSmp) :
    Tendsto (S.advSUF A) atTop (𝓝 (S.advSUFlim A)) ∧
      (∀ L, absDiff (S.advSUFlim A) (S.advSUF A L) ≤ Qs * (1 - S.pPreSmp) ^ L) ∧
      S.advSUFlim A = (S.ufcmaLim A).toOuterMeasure {x | S.SufWin x} :=
  ⟨(S.ufcma_tendsto hA hp0 _).1, (S.ufcma_tendsto hA hp0 _).2,
    (S.ufcmaLim_prob hA hp0 _).symm⟩

end Lim

end Scheme

end Falcon
