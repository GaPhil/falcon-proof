import FalconProof.Falcon.Prog

/-!
# Theorem 2: the budget hops (Claims 8 and 10) and Claim 9

* **Identical until the budget is exceeded** (`implP_agree`): a game with the budget `C_s` and the
  same game without it agree on every transition that stays within the budget (`InBudget`).
  Claim 8 (`G₂ → G₃`) is an instance of `budget_hop`; Claim 10 (`G₄ → G₅`) uses `implP_agree`.
* **The binomial bound** (`prob_overBudget_le`). In a game without the budget, let `X` be the
  number of successful repetitions (`‖s‖₂ ≤ β`) among the first `C_s` (`implX` counts them).
  Whatever the history, a repetition succeeds with probability at least `p` (`trialX_dom`, the
  domination step), so `Pr[C_s repetitions done and X ≤ j] ≤ Pr[B(C_s, p) ≤ j]` (`prob_X_le`).
  If the budget is exceeded, the `C_s` repetitions answered fewer than the `Q_s` signing queries,
  so `X ≤ Q_s`, and the probability is at most `∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ`.
* **Claim 9** (`G₃ → G₄`), as Claim 4 of Theorem 1: both games are the same randomised function
  of the tuple `(X₀ = (B, h), X₁, …, X_{C_s})` of the samples `X_i = (c_i, s_i)` of the
  repetitions (`gameP_eq_tupLaw`), and `pair_hop` (shared with Claim 4) applies data
  processing (Lemma 15), Lemma 16 for the tuple and for each pair `(c_i, s_i)`, and probability
  preservation (Lemma 14).
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-! ### Generic lemmas on runs -/

section Generic

open OC

variable {Q : Type} {R : Q → Type} {σ σ' α : Type}

/-- A run of `I` with part of its state forgotten is a run of `J`, if this holds for every
oracle call. -/
theorem run_map_proj (I : Impl Q R σ) (J : Impl Q R σ') (π : σ → σ')
    (h : ∀ q s, (I q s).map (fun x => (x.1, π x.2)) = J q (π s)) :
    ∀ (t : OC Q R α) (s : σ), (run I t s).map (fun x => (x.1, π x.2)) = run J t (π s)
  | .ret a, s => by simp [run_ret, PMF.pure_map]
  | .query q k, s => by
    rw [run_query, run_query, PMF.map_bind, ← h q s, PMF.bind_map]
    congr 1; funext x
    exact run_map_proj I J π h (k x.1) x.2

/-- A potential that no oracle call increases on average bounds its expectation at the end of
every run. -/
theorem run_pot_le (I : Impl Q R σ) (Φ : σ → ℝ≥0∞) (h : ∀ q s, ∑' x, I q s x * Φ x.2 ≤ Φ s) :
    ∀ (t : OC Q R α) (s : σ), ∑' x, run I t s x * Φ x.2 ≤ Φ s
  | .ret a, s => by rw [run_ret, tsum_pure_mul]
  | .query q k, s => by
    rw [run_query, tsum_bind_mul]
    exact (ENNReal.tsum_le_tsum fun x : R q × σ =>
      mul_le_mul_right (run_pot_le I Φ h (k x.1) x.2) _).trans (h q s)

/-- **Identical until bad.** If two implementations agree on all transitions between alive
states, then `Pr_I[E] ≤ Pr_J[E] + Pr_I[¬ alive]`. -/
theorem prob_le_add_bad {I J : Impl Q R σ} {alive : σ → Prop} (hI : DeadStable I alive)
    (hJ : DeadStable J alive)
    (hagree : ∀ q st x, alive st → alive x.2 → I q st x = J q st x) (E : α × σ → Prop)
    (t : OC Q R α) (st : σ) :
    (run I t st).toOuterMeasure {x | E x} ≤
      (run J t st).toOuterMeasure {x | E x} + (run I t st).toOuterMeasure {x | ¬ alive x.2} := by
  calc (run I t st).toOuterMeasure {x | E x}
      ≤ (run I t st).toOuterMeasure {x | E x ∧ alive x.2} +
          (run I t st).toOuterMeasure {x | ¬ alive x.2} := by
        refine (MeasureTheory.measure_mono fun y (hy : E y) => ?_).trans
          (MeasureTheory.measure_union_le _ _)
        by_cases h : alive y.2
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr h
    _ = (run J t st).toOuterMeasure {x | E x ∧ alive x.2} +
          (run I t st).toOuterMeasure {x | ¬ alive x.2} := by
        rw [prob_alive_eq hI hJ hagree E t st]
    _ ≤ _ := add_le_add (MeasureTheory.measure_mono fun x (hx : E x ∧ alive x.2) => hx.1) le_rfl

end Generic

lemma tsum_pmf_mul_add {β : Type} (P : PMF β) (f : β → ℝ≥0∞) (b : ℝ≥0∞) :
    ∑' x, P x * (f x + b) = ∑' x, P x * f x + b := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

/-- The budget `C_s` is not exceeded: no budget abort and at most `C_s` preimages sampled. -/
def InBudget (Cs : ℕ) (st : St PK M Salt C T) : Prop := st.ovr = false ∧ st.cnt ≤ Cs

lemma St.FlagLe.not_inBudget {Cs : ℕ} {s t : St PK M Salt C T} (h : FlagLe s t)
    (hs : ¬ InBudget Cs s) : ¬ InBudget Cs t := by
  rintro ⟨h1, h2⟩
  apply hs
  refine ⟨?_, h.2.2.trans h2⟩
  cases hs' : s.ovr
  · rfl
  · rw [h.1 hs'] at h1; exact absurd h1 (by simp)

lemma apply_eq_zero_of_not_inBudget {β : Type} {Cs : ℕ} (P : PMF (β × St PK M Salt C T))
    (h : ∀ y ∈ P.support, ¬ InBudget Cs y.2) (x : β × St PK M Salt C T) (hx : InBudget Cs x.2) :
    P x = 0 := by
  rw [PMF.apply_eq_zero_iff]
  exact fun hmem => h x hmem hx

/-- The rest of the repeat loop after a repetition with outcome `y`. -/
def contP (cap : Bool) (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) (ℓ : ℕ) (y : Option (Salt × T) × St PK M Salt C T) :
    PMF ((Salt × T) × St PK M Salt C T) :=
  if y.2.ok = false then PMF.pure (default, y.2)
  else match y.1 with
    | some σ => PMF.pure (σ, y.2.addSig m σ)
    | none => loopP cap tr m ℓ y.2

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
lemma loopP_succ (cap : Bool)
    (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T)) (m : M) (ℓ : ℕ)
    (st : St PK M Salt C T) : loopP cap tr m (ℓ + 1) st = (tr st).bind (contP cap tr m ℓ) := by
  rw [loopP]; rfl

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
lemma loopP_flagLe (cap : Bool)
    (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (htr : ∀ st, ∀ y ∈ (tr st).support, FlagLe st y.2) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), ∀ x ∈ (loopP cap tr m ℓ st).support, FlagLe st x.2
  | 0, st, x, hx => by
    simp only [loopP, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    cases cap
    · exact ⟨id, id, le_rfl⟩
    · exact ⟨fun _ => rfl, id, le_rfl⟩
  | ℓ + 1, st, x, hx => by
    rw [loopP_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    refine FlagLe.trans (htr st y hy) ?_
    unfold contP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact FlagLe.refl _
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact ⟨id, id, le_rfl⟩
      · exact loopP_flagLe cap tr htr m ℓ y.2 x hx

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### Monotonicity -/

omit [DecidableEq T] [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C]
  [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma outP_cnt (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V) :
    (S.outP pk m st r cv).2.cnt = st.cnt + 1 := by
  unfold outP; split_ifs
  · split <;> rfl
  · rfl

omit [DecidableEq T] [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C]
  [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma outP_ovr (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V) :
    (S.outP pk m st r cv).2.ovr = st.ovr := by
  unfold outP; split_ifs
  · split <;> rfl
  · rfl

omit [DecidableEq T] [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C]
  [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma outP_flagLe (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V) :
    FlagLe st (S.outP pk m st r cv).2 := by
  unfold outP
  split_ifs
  · split
    · exact ⟨id, fun _ => rfl, Nat.le_succ _⟩
    · exact ⟨id, id, Nat.le_succ _⟩
  · exact ⟨id, id, Nat.le_succ _⟩

omit [DecidableEq T] [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C]
  [Inhabited Salt] [Inhabited C] [Inhabited T] in
/-- An accepted repetition ends the loop: it either answers the query or aborts. -/
lemma outP_short (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V)
    (hs : S.short cv.2 = true) :
    (∃ σ, (S.outP pk m st r cv).1 = some σ) ∨ (S.outP pk m st r cv).2.ok = false := by
  unfold outP
  simp only [hs, ↓reduceIte]
  split
  · exact Or.inr (by simp [St.ok])
  · exact Or.inl ⟨_, rfl⟩

lemma trialP_flagLe (budget : Bool) (Cs : ℕ) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) :
    ∀ y ∈ (S.trialP budget Cs pk cs m st).support, FlagLe st y.2 := by
  intro y hy
  unfold trialP at hy
  split_ifs at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
    exact ⟨fun _ => rfl, id, le_rfl⟩
  · simp only [trialPCore, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨r, -, cv, -, rfl⟩ := hy
    exact S.outP_flagLe pk m st r cv

lemma implP_flagLe (budget cap : Bool) (Cs L : ℕ) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T) x, (S.implP budget cap Cs L pk cs q st) x ≠ 0 →
      FlagLe st x.2 := by
  intro q st x hx
  rw [← PMF.mem_support_iff] at hx
  cases q with
  | sign m =>
    change x ∈ (S.signImplP budget cap Cs L pk cs st m).support at hx
    unfold signImplP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact FlagLe.refl _
    · exact loopP_flagLe cap _ (S.trialP_flagLe budget Cs pk cs m) m L st x hx
  | hash y =>
    change x ∈ (hashImpl false hashLazy st y).support at hx
    unfold hashImpl at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact FlagLe.refl _
    · exact hashLazy_flagLe st y x hx

theorem implP_deadStable (budget cap : Bool) (Cs L : ℕ) (pk : PK) (cs : PMF (C × V)) (Cs' : ℕ) :
    DeadStable (S.implP budget cap Cs L pk cs) (InBudget Cs') :=
  fun q st x hst hx => (S.implP_flagLe budget cap Cs L pk cs q st x hx).not_inBudget hst

/-! ### Identical until the budget is exceeded -/

/-- A repetition with and without the budget agree on outcomes within the budget. -/
lemma trialP_agree (Cs Cs' : ℕ) (pk : PK) (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T)
    (y : Option (Salt × T) × St PK M Salt C T) (hy : InBudget Cs y.2) :
    S.trialP true Cs pk cs m st y = S.trialP false Cs' pk cs m st y := by
  unfold trialP
  simp only [Bool.false_eq_true, false_and, ↓reduceIte, true_and]
  by_cases hC : Cs ≤ st.cnt
  · simp only [hC, ↓reduceIte]
    refine (apply_eq_zero_of_not_inBudget _ ?_ y hy).trans
      (apply_eq_zero_of_not_inBudget _ ?_ y hy).symm
    · intro z hz
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [InBudget]
    · intro z hz
      simp only [trialPCore, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
      obtain ⟨r, -, cv, -, rfl⟩ := hz
      intro h; have := h.2; rw [S.outP_cnt] at this; omega
  · simp only [hC, ↓reduceIte]

/-- After an outcome over the budget, the rest of the loop stays over the budget. -/
lemma contP_zero (cap : Bool) (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (htr : ∀ st, ∀ y ∈ (tr st).support, FlagLe st y.2) (m : M) (ℓ Cs : ℕ)
    (y : Option (Salt × T) × St PK M Salt C T) (hy : ¬ InBudget Cs y.2)
    (x : (Salt × T) × St PK M Salt C T) (hx : InBudget Cs x.2) : contP cap tr m ℓ y x = 0 := by
  refine apply_eq_zero_of_not_inBudget _ (fun z hz => ?_) x hx
  unfold contP at hz
  split_ifs at hz
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hy
  · split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact fun h => hy ⟨h.1, h.2⟩
    · exact (loopP_flagLe cap tr htr m ℓ y.2 z hz).not_inBudget hy

/-- The repeat loops with and without the budget agree on outcomes within the budget, as long as
the loop has more repetitions left than the budget (`C_s < cnt + ℓ`). -/
lemma loopP_agree (Cs Cs' : ℕ) (cap₁ cap₂ : Bool) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), InBudget Cs st → Cs < st.cnt + ℓ →
      ∀ x : (Salt × T) × St PK M Salt C T, InBudget Cs x.2 →
        loopP cap₁ (S.trialP true Cs pk cs m) m ℓ st x =
          loopP cap₂ (S.trialP false Cs' pk cs m) m ℓ st x
  | 0, st, hst, hℓ, x, hx => absurd hst.2 (by omega)
  | ℓ + 1, st, hst, hℓ, x, hx => by
    rw [loopP_succ, loopP_succ, PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun y => ?_
    by_cases hy : InBudget Cs y.2
    · rw [S.trialP_agree Cs Cs' pk cs m st y hy]
      by_cases h0 : S.trialP false Cs' pk cs m st y = 0
      · rw [h0, zero_mul, zero_mul]
      congr 1
      have hcnt : y.2.cnt = st.cnt + 1 := by
        have hy' := (PMF.mem_support_iff _ _).2 h0
        simp only [trialP, Bool.false_eq_true, false_and, ↓reduceIte, trialPCore,
          PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy'
        obtain ⟨r, -, cv, -, rfl⟩ := hy'
        exact S.outP_cnt pk m st r cv
      unfold contP
      split_ifs
      · rfl
      · split
        · rfl
        · exact loopP_agree Cs Cs' cap₁ cap₂ pk cs m ℓ y.2 hy (by omega) x hx
    · rw [contP_zero cap₁ _ (S.trialP_flagLe true Cs pk cs m) m ℓ Cs y hy x hx,
        contP_zero cap₂ _ (S.trialP_flagLe false Cs' pk cs m) m ℓ Cs y hy x hx, mul_zero,
        mul_zero]

/-- **Identical until the budget is exceeded.** For `L > C_s`, a game with the budget `C_s` and a
game without it agree on all transitions within the budget. -/
theorem implP_agree (Cs Cs' L : ℕ) (hL : Cs < L) (cap₁ cap₂ : Bool) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T) x, InBudget Cs st → InBudget Cs x.2 →
      S.implP true cap₁ Cs L pk cs q st x = S.implP false cap₂ Cs' L pk cs q st x := by
  intro q st x hst hx
  cases q with
  | sign m =>
    change S.signImplP true cap₁ Cs L pk cs st m x = S.signImplP false cap₂ Cs' L pk cs st m x
    unfold signImplP
    split_ifs
    · rfl
    · exact S.loopP_agree Cs Cs' cap₁ cap₂ pk cs m L st hst (by omega) x hx
  | hash y => rfl

/-! ### The random variable `X` and the binomial bound -/

section Count

variable (Cs : ℕ) (pk : PK) (cs : PMF (C × V))

/-- A repetition of a game without the budget that also counts in `X` the successful repetitions
(`‖s‖₂ ≤ β`) among the first `C_s`. -/
def trialX (m : M) (sx : St PK M Salt C T × ℕ) :
    PMF (Option (Salt × T) × (St PK M Salt C T × ℕ)) :=
  (PMF.uniformOfFintype Salt).bind fun r => cs.map fun cv =>
    ((S.outP pk m sx.1 r cv).1, ((S.outP pk m sx.1 r cv).2,
      if sx.1.cnt < Cs ∧ S.short cv.2 = true then sx.2 + 1 else sx.2))

/-- The rest of the counting loop after a repetition with outcome `y`. -/
def contX (loop : St PK M Salt C T × ℕ → PMF ((Salt × T) × (St PK M Salt C T × ℕ))) (m : M)
    (y : Option (Salt × T) × (St PK M Salt C T × ℕ)) :
    PMF ((Salt × T) × (St PK M Salt C T × ℕ)) :=
  if y.2.1.ok = false then PMF.pure (default, y.2)
  else match y.1 with
    | some σ => PMF.pure (σ, (y.2.1.addSig m σ, y.2.2))
    | none => loop y.2

/-- The repeat loop of a game without the budget, counting `X`. -/
def loopX (cap : Bool) (m : M) : ℕ → St PK M Salt C T × ℕ →
    PMF ((Salt × T) × (St PK M Salt C T × ℕ))
  | 0, sx => PMF.pure (default,
      (if cap then { sx.1 with ovr := true } else sx.1.addSig m default, sx.2))
  | ℓ + 1, sx => (S.trialX Cs pk cs m sx).bind (contX (loopX cap m ℓ) m)

/-- The oracles of a game without the budget, counting `X`. -/
def implX (cap : Bool) (L : ℕ) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × ℕ) := fun q sx =>
  match q with
  | .sign m => if sx.1.ok = false then PMF.pure (default, sx) else S.loopX Cs pk cs cap m L sx
  | .hash x => (hashImpl false (hashLazy (C := C)) sx.1 x).map fun y => (y.1, (y.2, sx.2))

lemma trialX_map (Cs' : ℕ) (m : M) (st : St PK M Salt C T) (X : ℕ) :
    (S.trialX Cs pk cs m (st, X)).map (fun y => (y.1, y.2.1)) = S.trialP false Cs' pk cs m st := by
  simp only [trialX, trialP, Bool.false_eq_true, false_and, ↓reduceIte, trialPCore, PMF.map_bind,
    PMF.map_comp]
  rfl

lemma loopX_map (Cs' : ℕ) (cap : Bool) (m : M) : ∀ (ℓ : ℕ) (st : St PK M Salt C T) (X : ℕ),
    (S.loopX Cs pk cs cap m ℓ (st, X)).map (fun x => (x.1, x.2.1)) =
      loopP cap (S.trialP false Cs' pk cs m) m ℓ st
  | 0, st, X => by simp [loopX, loopP, PMF.pure_map]
  | ℓ + 1, st, X => by
    rw [loopX, loopP_succ, PMF.map_bind, ← S.trialX_map Cs pk cs Cs' m st X, PMF.bind_map]
    congr 1; funext y
    obtain ⟨o, st', X'⟩ := y
    simp only [Function.comp_apply, contX, contP]
    by_cases hd : st'.ok = false
    · simp [hd, PMF.pure_map]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rcases o with _ | σ
      · exact loopX_map Cs' cap m ℓ st' X'
      · simp [PMF.pure_map]

lemma implX_map (Cs' : ℕ) (cap : Bool) (L : ℕ) :
    ∀ q (sx : St PK M Salt C T × ℕ), (S.implX Cs pk cs cap L q sx).map (fun x => (x.1, x.2.1)) =
      S.implP false cap Cs' L pk cs q sx.1 := by
  intro q sx
  cases q with
  | sign m =>
    by_cases hd : sx.1.ok = false
    · rw [show S.implX Cs pk cs cap L (Qry.sign m) sx = PMF.pure (default, sx) from if_pos hd,
        show S.implP false cap Cs' L pk cs (Qry.sign m) sx.1 = PMF.pure (default, sx.1) from
          if_pos hd, PMF.pure_map]
    · rw [show S.implX Cs pk cs cap L (Qry.sign m) sx = S.loopX Cs pk cs cap m L sx from if_neg hd,
        show S.implP false cap Cs' L pk cs (Qry.sign m) sx.1 =
          loopP cap (S.trialP false Cs' pk cs m) m L sx.1 from if_neg hd]
      exact S.loopX_map Cs pk cs Cs' cap m L sx.1 sx.2
  | hash x =>
    simp only [implX, implP]
    rw [PMF.map_comp]
    exact PMF.map_id _

/-- **Domination step.** Whatever the history (the state `sx`), a repetition succeeds
(`‖s‖₂ ≤ β`) with probability at least `p`. So if a function of the outcome is at most `A` after
a success and at most `B ≥ A` after a failure, its expectation is at most `p A + (1 - p) B`. -/
lemma trialX_dom (m : M) (sx : St PK M Salt C T × ℕ) {p A B : ℝ≥0∞}
    (hp : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (hAB : A ≤ B)
    (g : Option (Salt × T) × (St PK M Salt C T × ℕ) → ℝ≥0∞)
    (hg : ∀ r cv, g ((S.outP pk m sx.1 r cv).1, ((S.outP pk m sx.1 r cv).2,
      if sx.1.cnt < Cs ∧ S.short cv.2 = true then sx.2 + 1 else sx.2)) ≤
        if cv ∈ {cv : C × V | S.short cv.2 = true} then A else B) :
    ∑' y, S.trialX Cs pk cs m sx y * g y ≤ p * A + (1 - p) * B := by
  simp only [trialX, tsum_bind_mul, tsum_map_mul]
  refine tsum_mul_le_of_le _ fun r _ => ?_
  exact (ENNReal.tsum_le_tsum fun cv => mul_le_mul_right (hg r cv) _).trans
    (tsum_ite_le cs _ hp hAB)

lemma binomCdf_step_pred {p : ℝ≥0∞} (n k : ℕ) :
    p * binomCdf p n (k - 1) + (1 - p) * binomCdf p n k ≤ binomCdf p (n + 1) k := by
  cases k with
  | zero => simp
  | succ k => rw [binomCdf_succ_succ]; simp

/-- The potential `Pr[B(C_s - cnt, p) ≤ j - X]` does not increase in one signing query. -/
theorem loopX_pot (cap : Bool) (m : M) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hp : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (j : ℕ) :
    ∀ (ℓ : ℕ) (sx : St PK M Salt C T × ℕ),
      ∑' x, S.loopX Cs pk cs cap m ℓ sx x * binomCdf p (Cs - x.2.1.cnt) (j + 1 - x.2.2) ≤
        binomCdf p (Cs - sx.1.cnt) (j + 1 - sx.2)
  | 0, sx => by cases cap <;> simp [loopX, tsum_pure_mul, St.addSig]
  | ℓ + 1, ⟨st, X⟩ => by
    set Φ : St PK M Salt C T × ℕ → ℝ≥0∞ := fun sx => binomCdf p (Cs - sx.1.cnt) (j + 1 - sx.2)
    have hcont : ∀ y, ∑' x, contX (S.loopX Cs pk cs cap m ℓ) m y x * Φ x.2 ≤ Φ y.2 := by
      intro y
      unfold contX
      split_ifs
      · exact (tsum_pure_mul _ _).le
      · split
        · exact (tsum_pure_mul _ _).le
        · exact loopX_pot cap m hp1 hp j ℓ y.2
    rw [loopX, tsum_bind_mul]
    refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (hcont y) _).trans ?_
    by_cases hC : st.cnt < Cs
    · obtain ⟨n, hn⟩ : ∃ n, Cs - st.cnt = n + 1 := ⟨Cs - st.cnt - 1, by omega⟩
      refine (S.trialX_dom Cs pk cs m (st, X) (A := binomCdf p n (j + 1 - X - 1))
        (B := binomCdf p n (j + 1 - X)) hp (binomCdf_mono_right p n (Nat.sub_le _ _))
        (fun y => Φ y.2) fun r cv => ?_).trans ?_
      · have hn' : Cs - (st.cnt + 1) = n := by omega
        simp only [Φ, S.outP_cnt, hn', hC, true_and, Set.mem_setOf_eq]
        split_ifs <;> simp [Nat.sub_sub]
      · simp only [Φ, hn]
        exact binomCdf_step_pred n (j + 1 - X)
    · have h0 : Cs - st.cnt = 0 := by omega
      refine (S.trialX_dom Cs pk cs m (st, X) (A := Φ (st, X)) (B := Φ (st, X)) hp le_rfl
        (fun y => Φ y.2) fun r cv => ?_).trans ?_
      · have h0' : Cs - (st.cnt + 1) = 0 := by omega
        simp only [Φ, S.outP_cnt, h0, h0', hC, false_and, ↓reduceIte]
        split_ifs <;> exact le_rfl
      · rw [← add_mul, add_tsub_cancel_of_le hp1, one_mul]

/-- **`X` dominates `B(C_s, p)`.** In every run, `Pr[C_s repetitions done and X ≤ j] ≤
Pr[B(C_s - cnt, p) ≤ j - X]` from the current state; from the start this is
`Pr[B(C_s, p) ≤ j] = ∑_{i=0}^{j} C(C_s,i)(1-p)^{C_s-i} pⁱ`. -/
theorem prob_X_le (cap : Bool) (L : ℕ) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hp : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (j : ℕ) {α : Type}
    (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α) (sx : St PK M Salt C T × ℕ) :
    (run (S.implX Cs pk cs cap L) t sx).toOuterMeasure {x | Cs ≤ x.2.1.cnt ∧ x.2.2 ≤ j} ≤
      binomCdf p (Cs - sx.1.cnt) (j + 1 - sx.2) := by
  classical
  set Φ : St PK M Salt C T × ℕ → ℝ≥0∞ := fun sx => binomCdf p (Cs - sx.1.cnt) (j + 1 - sx.2)
  have hstep : ∀ q sx, ∑' x, S.implX Cs pk cs cap L q sx x * Φ x.2 ≤ Φ sx := by
    intro q sx
    cases q with
    | sign m =>
      change ∑' x, (if sx.1.ok = false then PMF.pure (default, sx)
        else S.loopX Cs pk cs cap m L sx) x * Φ x.2 ≤ Φ sx
      split_ifs
      · rw [tsum_pure_mul]
      · exact S.loopX_pot Cs pk cs cap m hp1 hp j L sx
    | hash x =>
      change ∑' y, ((hashImpl false (hashLazy (C := C)) sx.1 x).map
        fun y => (y.1, (y.2, sx.2))) y * Φ y.2 ≤ Φ sx
      rw [tsum_map_mul]
      refine tsum_mul_le_of_le _ fun y hy => ?_
      have h1 := (hashImpl_preserves false sx.1 x y ((PMF.mem_support_iff _ _).2 hy)).1
      simp only [Φ, h1, le_refl]
  calc (run (S.implX Cs pk cs cap L) t sx).toOuterMeasure {x | Cs ≤ x.2.1.cnt ∧ x.2.2 ≤ j}
      = ∑' x, run (S.implX Cs pk cs cap L) t sx x *
          (if Cs ≤ x.2.1.cnt ∧ x.2.2 ≤ j then 1 else 0) := by
        rw [PMF.toOuterMeasure_apply]
        refine tsum_congr fun x => ?_
        by_cases h : Cs ≤ x.2.1.cnt ∧ x.2.2 ≤ j <;> simp [h, Set.indicator]
    _ ≤ ∑' x, run (S.implX Cs pk cs cap L) t sx x * Φ x.2 := by
        refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
        split_ifs with h
        · have h0 : Cs - x.2.1.cnt = 0 := by omega
          have h1 : j + 1 - x.2.2 = (j - x.2.2) + 1 := by omega
          simp [Φ, h0, h1]
        · exact zero_le
    _ ≤ Φ sx := run_pot_le _ Φ hstep t sx

/-- At most one success per signing query. -/
lemma loopX_count (cap : Bool) (m : M) : ∀ (ℓ : ℕ) (sx : St PK M Salt C T × ℕ),
    ∀ x ∈ (S.loopX Cs pk cs cap m ℓ sx).support, x.2.2 ≤ sx.2 + 1
  | 0, sx, x, hx => by
    simp only [loopX, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; simp
  | ℓ + 1, ⟨st, X⟩, x, hx => by
    rw [loopX, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    simp only [trialX, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨r, -, cv, -, rfl⟩ := hy
    generalize hX' : (if st.cnt < Cs ∧ S.short cv.2 = true then X + 1 else X) = X' at hx
    have h1 : X' ≤ X + 1 := by rw [← hX']; split_ifs <;> omega
    unfold contX at hx
    by_cases hd : (S.outP pk m st r cv).2.ok = false
    · rw [if_pos hd] at hx
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact h1
    rw [if_neg hd] at hx
    cases ho : (S.outP pk m st r cv).1 with
    | some σ =>
      simp only [ho, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact h1
    | none =>
      simp only [ho] at hx
      have hs : S.short cv.2 = false := by
        by_contra hs
        rcases S.outP_short pk m st r cv (by simpa using hs) with ⟨σ, hσ⟩ | hc
        · rw [ho] at hσ; cases hσ
        · exact hd hc
      have h2 : X' = X := by rw [← hX']; simp [hs]
      have := loopX_count cap m ℓ _ x hx
      simp only [h2] at this
      exact this

/-- In a run with at most `Q_s` signing queries, `X` grows by at most `Q_s`. -/
theorem runX_count (cap : Bool) (L : ℕ) {α : Type} :
    ∀ {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α}, Bounded Qry.isSign qs qh t →
      ∀ (sx : St PK M Salt C T × ℕ), ∀ x ∈ (run (S.implX Cs pk cs cap L) t sx).support,
        x.2.2 ≤ sx.2 + qs := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a =>
    intro sx x hx
    simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; simp
  | @queryA qs qh q k hq _ ih =>
    intro sx x hx
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h1 := ih y.1 y.2 x hx
    cases q with
    | hash _ => simp [Qry.isSign] at hq
    | sign m =>
      change y ∈ (if sx.1.ok = false then PMF.pure (default, sx)
        else S.loopX Cs pk cs cap m L sx).support at hy
      split_ifs at hy
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        simp only at h1; omega
      · have := S.loopX_count Cs pk cs cap m L sx y hy; omega
  | @queryB qs qh q k hq _ ih =>
    intro sx x hx
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have h1 := ih y.1 y.2 x hx
    cases q with
    | sign _ => simp [Qry.isSign] at hq
    | hash z =>
      change y ∈ ((hashImpl false (hashLazy (C := C)) sx.1 z).map
        fun y => (y.1, (y.2, sx.2))).support at hy
      rw [PMF.support_map] at hy
      obtain ⟨w, -, rfl⟩ := hy
      exact h1
  | mono _ hs _ ih =>
    intro sx x hx
    have := ih sx x hx; omega

end Count

/-- Without the budget, a game aborts by running out of repetitions only after more than
`C_s` preimages, if `L > C_s`. -/
lemma loopP_ovr (Cs Cs' : ℕ) (cap : Bool) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), (st.ovr = true → Cs < st.cnt) → Cs < st.cnt + ℓ →
      ∀ x ∈ (loopP cap (S.trialP false Cs' pk cs m) m ℓ st).support,
        x.2.ovr = true → Cs < x.2.cnt
  | 0, st, _, hℓ, x, hx => by
    simp only [loopP, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
    cases cap <;> exact fun _ => by simpa using hℓ
  | ℓ + 1, st, hst, hℓ, x, hx => by
    rw [loopP_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    simp only [trialP, Bool.false_eq_true, false_and, ↓reduceIte, trialPCore,
      PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨r, -, cv, -, rfl⟩ := hy
    have hy1 : (S.outP pk m st r cv).2.ovr = true → Cs < (S.outP pk m st r cv).2.cnt := by
      rw [S.outP_ovr, S.outP_cnt]; intro h; have := hst h; omega
    unfold contP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy1
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy1
      · exact loopP_ovr Cs Cs' cap pk cs m ℓ _ hy1 (by rw [S.outP_cnt]; omega) x hx

lemma implP_ovr (Cs Cs' L : ℕ) (hL : Cs < L) (cap : Bool) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T), (st.ovr = true → Cs < st.cnt) →
      ∀ x ∈ (S.implP false cap Cs' L pk cs q st).support, x.2.ovr = true → Cs < x.2.cnt := by
  intro q st hst x hx
  cases q with
  | sign m =>
    change x ∈ (S.signImplP false cap Cs' L pk cs st m).support at hx
    unfold signImplP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hst
    · exact S.loopP_ovr Cs Cs' cap pk cs m L st hst (by omega) x hx
  | hash y =>
    change x ∈ (hashImpl false hashLazy st y).support at hx
    obtain ⟨h1, h2, -⟩ := hashImpl_preserves false st y x hx
    rw [h1, h2]; exact hst

/-- **The binomial bound of Claim 8.** In a game without the budget whose repetitions
succeed with probability at least `p`, the budget `C_s` is exceeded with probability at most
`Pr[X ≤ Q_s] ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ`. -/
theorem prob_overBudget_le (cap : Bool) (Cs Cs' L : ℕ) (hL : Cs < L) (pk : PK)
    (cs : PMF (C × V)) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hp : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) {α : Type} {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α} (ht : Bounded Qry.isSign Qs QH t) :
    (run (S.implP false cap Cs' L pk cs) t St.init).toOuterMeasure {x | ¬ InBudget Cs x.2} ≤
      binomCdf p Cs (Qs + 1) := by
  have hmap := run_map_proj (S.implX Cs pk cs cap L) (S.implP false cap Cs' L pk cs) Prod.fst
    (S.implX_map Cs pk cs Cs' cap L) t (St.init, 0)
  have hinv := run_support_inv _ (fun st : St PK M Salt C T => st.ovr = true → Cs < st.cnt)
    (S.implP_ovr Cs Cs' L hL cap pk cs) t St.init (by simp [St.init])
  rw [show (St.init, 0).1 = (St.init : St PK M Salt C T) from rfl] at hmap
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ fun x ⟨hx, hsupp⟩ => ?_).trans
    ((S.prob_X_le Cs pk cs cap L hp1 hp Qs t (St.init, 0)).trans (by simp [St.init]))
  have hx' : ¬ InBudget Cs x.2.1 := hx
  have hsupp' : (x.1, x.2.1) ∈ (run (S.implP false cap Cs' L pk cs) t St.init).support := by
    rw [← hmap, PMF.support_map]; exact ⟨x, hsupp, rfl⟩
  have h1 := hinv _ hsupp'
  have h2 := S.runX_count Cs pk cs cap L ht (St.init, 0) x hsupp
  refine ⟨?_, by simpa using h2⟩
  simp only [InBudget, not_and, not_le] at hx' h1
  by_cases ho : x.2.1.ovr = true
  · exact (h1 ho).le
  · exact (hx' (by simpa using ho)).le

/-- `p ≤ Pr[‖s‖₂ ≤ β]` for `c ← U(R_q)`, `s ← D c`, if this holds for every `D c`. -/
lemma pjoint_short_ge (D : C → PMF V) {p : ℝ≥0∞}
    (hp : ∀ c, p ≤ (D c).toOuterMeasure {s | S.short s = true}) :
    p ≤ (pjoint (PMF.uniformOfFintype C) D).toOuterMeasure {cv | S.short cv.2 = true} := by
  rw [pjoint, PMF.toOuterMeasure_bind_apply]
  calc p = ∑' c, (PMF.uniformOfFintype C) c * p := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun c => by
        rw [PMF.toOuterMeasure_map_apply]
        exact mul_le_mul_right (hp c) _

/-- A bound on every run of the adversary gives the bound for the games. -/
lemma gameP_le_add (A : Adversary PK M Salt C T) (b₁ a₁ b₂ a₂ : Bool) (Cs₁ L₁ Cs₂ L₂ : ℕ)
    (cs₁ cs₂ : SK → PK → PMF (C × V)) (E : Outcome PK M Salt C T → Prop) (ε : ℝ≥0∞)
    (h : ∀ k, S.gen k ≠ 0 → ∀ t, (A k.2) t ≠ 0 →
      (run (S.implP b₁ a₁ Cs₁ L₁ k.2 (cs₁ k.1 k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | E (k.2, x)} ≤
        (run (S.implP b₂ a₂ Cs₂ L₂ k.2 (cs₂ k.1 k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | E (k.2, x)} + ε) :
    (S.gameP A b₁ a₁ Cs₁ L₁ cs₁).toOuterMeasure {x | E x} ≤
      (S.gameP A b₂ a₂ Cs₂ L₂ cs₂).toOuterMeasure {x | E x} + ε := by
  rw [gameP_prob, gameP_prob]
  calc _ ≤ ∑' k, S.gen k * ∑' t, (A k.2) t *
          ((run (S.implP b₂ a₂ Cs₂ L₂ k.2 (cs₂ k.1 k.2)) (withVer k.2 t) St.init).toOuterMeasure
            {x | E (k.2, x)} + ε) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases hk : S.gen k = 0
        · simp [hk]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun t => ?_) _
        by_cases ht : (A k.2) t = 0
        · simp [ht]
        exact mul_le_mul_right (h k hk t ht) _
    _ = _ := by simp_rw [tsum_pmf_mul_add]

/-! ### Claim 8 -/

/-- **The budget hop of Claim 8.** For `L > C_s`, the game with the budget
`C_s` and the same game without it agree until the budget is exceeded (`implP_agree`). In the
game without the budget, whose repetitions succeed with probability at least `p`, this happens
with probability at most `∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ` (`prob_overBudget_le`). Hence
`|Pr[G ⇒ 1] - Pr[G' ⇒ 1]|` is at most that sum, for every event `E`. -/
theorem budget_hop (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) (hL : Cs < L)
    (cap₁ cap₂ : Bool) (cs : SK → PK → PMF (C × V)) {p : ℝ≥0∞}
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hp : ∀ k, S.gen k ≠ 0 → p ≤ (cs k.1 k.2).toOuterMeasure {cv | S.short cv.2 = true})
    (E : Outcome PK M Salt C T → Prop) :
    absDiff ((S.gameP A true cap₁ Cs L cs).toOuterMeasure {x | E x})
        ((S.gameP A false cap₂ 0 L cs).toOuterMeasure {x | E x}) ≤ binomCdf p Cs (Qs + 1) := by
  have hp1 : p ≤ 1 := by
    obtain ⟨k, hk⟩ := S.gen.support_nonempty
    exact (hp k ((PMF.mem_support_iff _ _).1 hk)).trans (toOuterMeasure_le_one _ _)
  have hbad : ∀ k, S.gen k ≠ 0 → ∀ t, (A k.2) t ≠ 0 →
      (run (S.implP false cap₂ 0 L k.2 (cs k.1 k.2)) (withVer k.2 t) St.init).toOuterMeasure
        {x | ¬ InBudget Cs x.2} ≤ binomCdf p Cs (Qs + 1) := fun k hk t ht =>
    S.prob_overBudget_le cap₂ Cs 0 L hL k.2 _ hp1 (hp k hk) (bounded_withVer k.2 (hA k.2 t ht))
  rw [absDiff_le_iff]
  constructor
  · refine S.gameP_le_add A _ _ _ _ _ _ _ _ _ _ _ _ fun k hk t ht => ?_
    refine (prob_run_le_add_dead (S.implP_deadStable true cap₁ Cs L k.2 _ Cs)
      (S.implP_deadStable false cap₂ 0 L k.2 _ Cs) (S.implP_agree Cs 0 L hL cap₁ cap₂ k.2 _)
      (fun x => E (k.2, x)) (withVer k.2 t) St.init).trans ?_
    exact add_le_add (MeasureTheory.measure_mono fun x (hx : E (k.2, x) ∧ _) => hx.1)
      (hbad k hk t ht)
  · refine S.gameP_le_add A _ _ _ _ _ _ _ _ _ _ _ _ fun k hk t ht => ?_
    refine (prob_le_add_bad (S.implP_deadStable false cap₂ 0 L k.2 _ Cs)
      (S.implP_deadStable true cap₁ Cs L k.2 _ Cs)
      (fun q st x hst hx => (S.implP_agree Cs 0 L hL cap₁ cap₂ k.2 _ q st x hst hx).symm)
      (fun x => E (k.2, x)) (withVer k.2 t) St.init).trans ?_
    exact add_le_add_right (hbad k hk t ht) _

/-- **Claim 8.** `|Pr[G₂ ⇒ 1] - Pr[G₃ ⇒ 1]| ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ` for
`p = p_PreSmp,β`: the budget hop (`budget_hop`) for the sampler `c ← U(R_q)`,
`s ← PreSmp(B, s, (c, 0))`. -/
theorem claim8 (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) (hL : Cs < L)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    absDiff ((Thm2.game2 S A L).toOuterMeasure {x | S.EvB x})
        ((Thm2.game3 S A Cs L).toOuterMeasure {x | S.EvB x}) ≤
      binomCdf S.pPreSmp Cs (Qs + 1) := by
  rw [absDiff_comm]
  exact S.budget_hop A Cs L Qs QH hL true false S.csReal hA
    (fun k hk => S.pjoint_short_ge (S.preSmp k.1) (S.pPreSmp_le k hk)) S.EvB

/-! ### Claim 9: `G₃ → G₄` -/

section Tape

variable (Cs : ℕ) (pk : PK)

/-- A repetition of `G₃`/`G₄` that takes its sample `X_i = (c_i, s_i)` from the head of the
tuple. -/
def trialPT (m : M) (sτ : St PK M Salt C T × List (C × V)) :
    PMF (Option (Salt × T) × (St PK M Salt C T × List (C × V))) :=
  if Cs ≤ sτ.1.cnt then PMF.pure (none, ({ sτ.1 with ovr := true }, sτ.2))
  else (PMF.uniformOfFintype Salt).bind fun r =>
    match sτ.2 with
    | [] => PMF.pure (none, ({ sτ.1 with ovr := true }, []))
    | x :: τ => PMF.pure ((S.outP pk m sτ.1 r x).1, ((S.outP pk m sτ.1 r x).2, τ))

/-- The repeat loop of `G₃`/`G₄` reading the tuple. -/
def loopPT (m : M) : ℕ → St PK M Salt C T × List (C × V) →
    PMF ((Salt × T) × (St PK M Salt C T × List (C × V)))
  | 0, sτ => PMF.pure (default, ({ sτ.1 with ovr := true }, sτ.2))
  | ℓ + 1, sτ => (S.trialPT Cs pk m sτ).bind fun y =>
      if y.2.1.ok = false then PMF.pure (default, y.2)
      else match y.1 with
        | some σ => PMF.pure (σ, (y.2.1.addSig m σ, y.2.2))
        | none => loopPT m ℓ y.2

/-- Oracles of `G₃`/`G₄` reading the samples from the tuple. -/
def implPT (L : ℕ) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List (C × V)) := fun q sτ =>
  match q with
  | .sign m => if sτ.1.ok = false then PMF.pure (default, sτ) else S.loopPT Cs pk m L sτ
  | .hash x => (hashImpl false (hashLazy (C := C)) sτ.1 x).map fun y => (y.1, (y.2, sτ.2))

variable (cs : PMF (C × V))

lemma trialPT_joint (m : M) (st : St PK M Salt C T) (n : ℕ) (hC : ¬ Cs ≤ st.cnt) {γ : Type}
    (G : Option (Salt × T) × (St PK M Salt C T × List (C × V)) → PMF γ) :
    (listIID cs (n + 1)).bind (fun τ => (S.trialPT Cs pk m (st, τ)).bind G) =
      (S.trialP true Cs pk cs m st).bind fun y =>
        (listIID cs (n + 1 - (y.2.cnt - st.cnt))).bind fun τ => G (y.1, (y.2, τ)) := by
  simp only [trialPT, trialP, hC, and_false, ↓reduceIte, trialPCore, PMF.bind_bind]
  rw [listIID_succ_bind]
  conv_lhs => arg 2; ext x; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  simp only [PMF.pure_bind, PMF.bind_map, Function.comp_def, S.outP_cnt,
    show st.cnt + 1 - st.cnt = 1 by omega, Nat.add_sub_cancel]

lemma trialP_true_cnt (m : M) (st : St PK M Salt C T) :
    ∀ y ∈ (S.trialP true Cs pk cs m st).support, st.cnt ≤ y.2.cnt ∧ y.2.cnt ≤ st.cnt + 1 ∧
      (st.cnt ≤ Cs → y.2.cnt ≤ Cs) := by
  intro y hy
  unfold trialP at hy
  split_ifs at hy with hC
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp
  · simp only [trialPCore, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨r, -, cv, -, rfl⟩ := hy
    rw [S.outP_cnt]
    simp only [true_and, not_le] at hC
    omega

lemma loopP_true_cnt (m : M) : ∀ (ℓ : ℕ) (st : St PK M Salt C T),
    ∀ x ∈ (loopP true (S.trialP true Cs pk cs m) m ℓ st).support,
      st.cnt ≤ x.2.cnt ∧ (st.cnt ≤ Cs → x.2.cnt ≤ Cs) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro st x hx
    simp only [loopP, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; simp
  | succ ℓ ih =>
    intro st x hx
    rw [loopP_succ, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨h1, -, h3⟩ := S.trialP_true_cnt Cs pk cs m st y hy
    unfold contP at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨h1, h3⟩
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
        exact ⟨h1, h3⟩
      · obtain ⟨h4, h5⟩ := ih y.2 x hx
        exact ⟨h1.trans h4, fun h => h5 (h3 h)⟩

theorem loopPT_joint (m : M) : ∀ (ℓ : ℕ) (st : St PK M Salt C T) (n : ℕ), st.cnt ≤ Cs →
    Cs - st.cnt ≤ n →
      (listIID cs n).bind (fun τ => S.loopPT Cs pk m ℓ (st, τ)) =
        (loopP true (S.trialP true Cs pk cs m) m ℓ st).bind fun y =>
          (listIID cs (n - (y.2.cnt - st.cnt))).map fun τ => (y.1, (y.2, τ))
  | 0, st, n, _, _ => by
    simp only [loopPT, loopP, ↓reduceIte, PMF.pure_bind, Nat.sub_self, Nat.sub_zero]
    rw [← PMF.bind_pure_comp]
    rfl
  | ℓ + 1, st, n, hst, hn => by
    by_cases hC : Cs ≤ st.cnt
    · simp only [loopPT, loopP_succ, contP, trialPT, trialP, hC, and_self, ↓reduceIte,
        PMF.pure_bind, St.ok, Bool.not_true, Bool.false_and, Nat.sub_self, Nat.sub_zero]
      rw [← PMF.bind_pure_comp]
      rfl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [loopPT, loopP_succ, PMF.bind_bind]
    rw [S.trialPT_joint Cs pk cs m st n' hC]
    refine bind_congr_support _ _ _ fun y hy => ?_
    obtain ⟨hle, hy1, -⟩ := S.trialP_true_cnt Cs pk cs m st y hy
    unfold contP
    by_cases hd : y.2.ok = false
    · simp only [hd, ↓reduceIte, PMF.pure_bind]
      rw [← PMF.bind_pure_comp]
      rfl
    · have hd' : y.2.ok = true := by simpa using hd
      rcases y with ⟨_ | σ, st'⟩
      · simp only at hd' hle hy1
        simp only [hd', Bool.true_eq_false, ↓reduceIte]
        rw [loopPT_joint m ℓ st' _ (by omega) (by omega)]
        refine bind_congr_support _ _ _ fun z hz => ?_
        have hz' := (S.loopP_true_cnt Cs pk cs m ℓ st' z hz).1
        congr 2
        omega
      · simp only at hd'
        simp only [hd', Bool.true_eq_false, ↓reduceIte, PMF.pure_bind, St.addSig_cnt]
        rw [← PMF.bind_pure_comp]
        rfl

/-- **The game reads the tuple.** Running `G₃` (or `G₄`) is the same as sampling the tuple of
`n ≥ C_s - cnt` i.i.d. samples and running the game that reads them in order. -/
theorem runP_tape_eq (L : ℕ) {α : Type} (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α) :
    ∀ (st : St PK M Salt C T) (n : ℕ), st.cnt ≤ Cs → Cs - st.cnt ≤ n →
      (listIID cs n).bind (fun τ => (run (S.implPT Cs pk L) t (st, τ)).map fun x => (x.1, x.2.1)) =
        run (S.implP true true Cs L pk cs) t st := by
  induction t with
  | ret a =>
    intro st n _ _
    simp [run_ret, PMF.pure_map, PMF.bind_const]
  | query q k ih =>
    intro st n hst hn
    cases q with
    | sign m =>
      change (listIID cs n).bind (fun τ => ((S.implPT Cs pk L (Qry.sign m) (st, τ)).bind
          fun y => run (S.implPT Cs pk L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
        (S.signImplP true true Cs L pk cs st m).bind fun y =>
          run (S.implP true true Cs L pk cs) (k y.1) y.2
      by_cases hd : st.ok = false
      · simp only [implPT, signImplP, hd, ↓reduceIte, PMF.pure_bind]
        exact ih default st n hst hn
      · have hd' : st.ok = true := by simpa using hd
        simp only [implPT, signImplP, hd', Bool.true_eq_false, ↓reduceIte]
        change ((listIID cs n).bind fun τ => ((S.loopPT Cs pk m L (st, τ)).bind
            fun y : (Salt × T) × (St PK M Salt C T × List (C × V)) =>
              run (S.implPT Cs pk L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
          (loopP true (S.trialP true Cs pk cs m) m L st).bind
            fun y : (Salt × T) × St PK M Salt C T =>
              run (S.implP true true Cs L pk cs) (k y.1) y.2
        simp only [PMF.map_bind]
        rw [← PMF.bind_bind, S.loopPT_joint Cs pk cs m L st n hst hn, PMF.bind_bind]
        refine bind_congr_support _ _ _ fun y hy => ?_
        obtain ⟨h2, h1⟩ := S.loopP_true_cnt Cs pk cs m L st y hy
        rw [PMF.bind_map]
        exact ih y.1 y.2 _ (h1 hst) (by have := h1 hst; omega)
    | hash x =>
      change (listIID cs n).bind (fun τ => (((hashImpl false (hashLazy (C := C)) st x).map
          fun y => (y.1, (y.2, τ))).bind
            fun y => run (S.implPT Cs pk L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
        (hashImpl false hashLazy st x).bind fun y => run (S.implP true true Cs L pk cs) (k y.1) y.2
      simp only [PMF.bind_map, PMF.map_bind]
      rw [PMF.bind_comm]
      refine bind_congr_support _ _ _ fun y hy => ?_
      have h1 := (hashImpl_preserves false st x y hy).1
      exact ih y.1 y.2 n (by omega) (by omega)

end Tape

/-- The game `G₃`/`G₄` run on the key `k = (B, h)` with the tuple entries
`τ = (X₁, …, X_{C_s})`. -/
def gameOfTuple (A : Adversary PK M Salt C T) (Cs L : ℕ) (k : SK × PK) (τ : List (C × V)) :
    PMF (Outcome PK M Salt C T) :=
  (A k.2).bind fun t =>
    (run (S.implPT Cs k.2 L) (withVer k.2 t) (St.init, τ)).map fun x => (k.2, (x.1, x.2.1))

/-- **`G₃` and `G₄` are the same randomised function of the tuple
`(X₀ = (B, h), X₁, …, X_{C_s})`**, `X_i = (c_i, s_i) ← cs` i.i.d. given the key. -/
theorem gameP_eq_tupLaw (A : Adversary PK M Salt C T) (Cs L : ℕ)
    (cs : SK → PK → PMF (C × V)) :
    S.gameP A true true Cs L cs =
      (tupleLaw (keyCond S.gen fun k => cs k.1 k.2) (Cs + 1)).bind fun x =>
        S.gameOfTuple A Cs L (tupKey Cs x) (tupList Cs x) := by
  have hmap : (tupleLaw (keyCond S.gen fun k => cs k.1 k.2) (Cs + 1)).bind (fun x =>
        S.gameOfTuple A Cs L (tupKey Cs x) (tupList Cs x)) =
      ((tupleLaw (keyCond S.gen fun k => cs k.1 k.2) (Cs + 1)).map
        fun x => (tupKey Cs x, tupList Cs x)).bind fun kτ => S.gameOfTuple A Cs L kτ.1 kτ.2 := by
    rw [PMF.bind_map]; rfl
  rw [hmap, tupLaw_keyCond, PMF.bind_bind]
  unfold gameP
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def, gameOfTuple]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun t => ?_)
  rw [← S.runP_tape_eq Cs k.2 (cs k.1 k.2) L (withVer k.2 t) St.init Cs
    (by simp [St.init]) (by simp [St.init]), PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

/-- **Claim 9: the Rényi hop `G₃ → G₄`.** For every `a_p ∈ (1, ∞)` and every event `E`,
`Pr[G₃ ⇒ 1] ≤ (r_p^{C_s} · Pr[G₄ ⇒ 1])^{(a_p-1)/a_p}`. As the paper says, the proof is that of
Claim 4: both games are the same randomised function of the tuple `((B, h), (c₁, s₁), …,
(c_{C_s}, s_{C_s}))` (`gameP_eq_tupLaw`), and `pair_hop`, the step shared with Claim 4, applies
Lemmas 15, 16 and 14. The maximum is assumed finite (`hr`). -/
theorem claim9 {a : ℝ} (ha : 1 < a) (hr : S.rP a ≠ ⊤) (A : Adversary PK M Salt C T)
    (Cs L : ℕ) (E : Set (Outcome PK M Salt C T)) :
    (Thm2.game3 S A Cs L).toOuterMeasure E ≤
      (S.rP a ^ Cs * (Thm2.game4 S A Cs L).toOuterMeasure E) ^ ((a - 1) / a) := by
  rw [Thm2.game3, Thm2.game4, S.gameP_eq_tupLaw, S.gameP_eq_tupLaw]
  exact pair_hop ha S.gen (fun _ => PMF.uniformOfFintype C) (fun k => S.preSmp k.1)
    (fun k => S.dLat k.2) hr (fun k hk c => S.prenyi_le_rP a k hk c) Cs _ E

end Scheme

end Falcon
