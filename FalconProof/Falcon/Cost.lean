import FalconProof.Falcon.Theorem2

/-!
# The running times `t_B ≈ t_A` and `t_C ≈ t_A` (Theorems 1 and 2)

Theorems 1 and 2 state that the reductions `B` (against `(Q_H + 1)`-R-ISIS) and `C` (against
`Q_s`-R-SPISIS) run in time `t_B ≈ t_A` and `t_C ≈ t_A`. The paper has no cost model; `≈` means
that `B` and `C` run `A` once and add a simulation of `A`'s oracles whose effort is small.

Lean does not model time steps. An adversary is a distribution over query trees, and a
reduction is a `PMF` over its outputs, so the number of computation steps of `A`, `B` or `C` is
not defined. What can be stated is the following.

* **`A` runs once.** `redB_runs_A_once` and `redC_runs_A_once`: `B` and `C` sample `A`'s query
  tree once and run it against an oracle implementation, an initial state and an output map
  that are fixed before `A` is (the existential quantifier comes before `∀ A`).
* **The effort of the simulation.** `SimCount` counts the sampling operations of the
  simulation: samples `s ← D_{R,s}` (`gauss`), salts `r ← {0,1}^k` (`salt`), challenge targets
  used (`tgt`) and fresh random oracle values `c ← U(R_q)` (`unif`). `implTapeCnt` and `implCCnt`
  are the oracle implementations of `B` (`implTape` of `Reduction.lean`) and `C` (`implC` of
  `Claim11.lean`) with a counter that is incremented next to each sampling operation. Their
  projections are `implTape` and `implC` (`implTapeCnt_proj`, `implCCnt_proj`), and `redBCnt`,
  `redCCnt` are `B` and `C` with the counter as a second output (`redBCnt_fst`,
  `redCCnt_fst`).
* `redB_cost`: for an adversary with at most `Q_s` signing and `Q_H` hash queries, every run of
  `B` makes at most `C_s` Gaussian samples, at most `C_s + 1` salt samples, uses at most
  `Q_H + 1` R-ISIS targets and samples no uniform value.
* `redC_cost`: every run of `C` makes no Gaussian sample, at most `Q_s` salt samples, uses at
  most `Q_s` R-SPISIS samples and samples at most `Q_H + 1` uniform random oracle values.

This is the formal content of `t_B ≈ t_A` and `t_C ≈ t_A`. The signing oracle of the real game
`G₀` samples one preimage per repetition, so `B`'s at most `C_s` Gaussian samples replace the
`PreSmp` calls of the real signing oracle (`C_s` is the budget of Theorems 1 and 2). The output
step of `B` and `C` (one recomputation `s₁* := c* − s₂*·h mod q` and one search through the
targets) is not counted.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-! ### Counting along a run -/

/-- The sampling operations of a simulation: samples `s ← D_{R,s}` (`gauss`), salts
`r ← {0,1}^k` (`salt`), challenge targets used (`tgt`) and fresh uniform random oracle values
`c ← U(R_q)` (`unif`). -/
structure SimCount where
  gauss : ℕ
  salt : ℕ
  tgt : ℕ
  unif : ℕ

/-- No operation counted. -/
def SimCount.zero : SimCount := ⟨0, 0, 0, 0⟩

section Generic

open OC

variable {Q : Type} {R : Q → Type} {σ K α : Type}

/-- If each oracle call of `I'` on `σ × K` forgets to the call of `I` on `σ`, so does every
run. -/
theorem run_proj (I : Impl Q R σ) (I' : Impl Q R (σ × K))
    (h : ∀ q s k, (I' q (s, k)).map (fun x => (x.1, x.2.1)) = I q s) :
    ∀ (t : OC Q R α) (s : σ) (k : K),
      (run I' t (s, k)).map (fun x => (x.1, x.2.1)) = run I t s
  | .ret a, s, k => by simp [run_ret, PMF.pure_map]
  | .query q c, s, k => by
    rw [run_query, run_query, ← h q s k, PMF.map_bind, PMF.bind_map]
    congr 1
    funext x
    exact run_proj I I' h (c x.1) x.2.1 x.2.2

/-- **An invariant indexed by the remaining query budgets.** If an oracle call from a state
satisfying `Inv` with one more query of its kind left ends in a state satisfying `Inv`, every
run of a bounded tree ends in a state satisfying `Inv 0 0`. -/
theorem run_support_budget (isA : Q → Bool) (I : Impl Q R σ) (Inv : ℕ → ℕ → σ → Prop)
    (hanti : ∀ qs qh qs' qh' st, qs ≤ qs' → qh ≤ qh' → Inv qs' qh' st → Inv qs qh st)
    (hA : ∀ q st qs qh, isA q = true → Inv (qs + 1) qh st →
      ∀ x ∈ (I q st).support, Inv qs qh x.2)
    (hB : ∀ q st qs qh, isA q = false → Inv qs (qh + 1) st →
      ∀ x ∈ (I q st).support, Inv qs qh x.2) :
    ∀ {qs qh : ℕ} {t : OC Q R α}, Bounded isA qs qh t →
      ∀ st, Inv qs qh st → ∀ x ∈ (run I t st).support, Inv 0 0 x.2 := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a =>
    intro st hst x hx
    simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact hanti 0 0 qs qh st (Nat.zero_le _) (Nat.zero_le _) hst
  | @queryA qs qh q k hq _ ih =>
    intro st hst x hx
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact ih y.1 y.2 (hA q st qs qh hq hst y hy) x hx
  | @queryB qs qh q k hq _ ih =>
    intro st hst x hx
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact ih y.1 y.2 (hB q st qs qh hq hst y hy) x hx
  | mono _ hs hh ih =>
    intro st hst
    exact ih st (hanti _ _ _ _ st hs hh hst)

end Generic

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### The reduction `B` of Figure 8 with its operations counted -/

/-- One repetition of `B`'s signing loop (the repetition of `G₅` of Theorem 1, `trial false`)
with the salt and the Gaussian sample counted. -/
def trialCnt (Cs : ℕ) (pk : PK) (m : M) (sk : St PK M Salt C T × SimCount) :
    PMF (Option (Salt × T) × (St PK M Salt C T × SimCount)) :=
  if Cs ≤ sk.1.cnt then PMF.pure (none, ({ sk.1 with ovr := true }, sk.2))
  else (PMF.uniformOfFintype Salt).bind fun r =>
    match List.lookup (pk, r, m) sk.1.tab with
    | some _ => PMF.pure (none, ({ sk.1 with coll := true }, { sk.2 with salt := sk.2.salt + 1 }))
    | none => S.gauss.map fun s =>
        ((S.trialOut pk m sk.1 r (S.f pk s, s)).1, ((S.trialOut pk m sk.1 r (S.f pk s, s)).2,
          { sk.2 with salt := sk.2.salt + 1, gauss := sk.2.gauss + 1 }))

/-- `B`'s signing loop (`signLoop false`) with its operations counted. -/
def loopCnt (Cs : ℕ) (pk : PK) (m : M) :
    ℕ → St PK M Salt C T × SimCount → PMF ((Salt × T) × (St PK M Salt C T × SimCount))
  | 0, sk => PMF.pure (default, (sk.1.addSig m default, sk.2))
  | ℓ + 1, sk => (S.trialCnt Cs pk m sk).bind fun y =>
      if y.2.1.ok = false then PMF.pure (default, y.2)
      else match y.1 with
        | some σ => PMF.pure (σ, (y.2.1.addSig m σ, y.2.2))
        | none => loopCnt Cs pk m ℓ y.2

/-- `B`'s random oracle (`hashTape`) with the targets used counted. -/
def hashTapeCnt (st : St PK M Salt C T) (τ : List C) (k : SimCount) (x : PK × Salt × M) :
    PMF (C × ((St PK M Salt C T × List C) × SimCount)) :=
  if st.ok = false then PMF.pure (default, ((st, τ), k)) else
  match List.lookup x st.tab with
  | some c => PMF.pure (c, ((st, τ), k))
  | none => match τ with
    | [] => PMF.pure (default, ((st, τ), k))
    | c :: τ' => PMF.pure (c, (({ st with tab := (x, c) :: st.tab, nh := st.nh + 1 }, τ'),
        { k with tgt := k.tgt + 1 }))

/-- **The oracles of `B` with a counter.** -/
def implTapeCnt (Cs L : ℕ) (pk : PK) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) ((St PK M Salt C T × List C) × SimCount) :=
  fun q x =>
  match q with
  | .sign m => if x.1.1.ok = false then PMF.pure (default, x)
      else (S.loopCnt Cs pk m L (x.1.1, x.2)).map fun y => (y.1, ((y.2.1, x.1.2), y.2.2))
  | .hash h => hashTapeCnt x.1.1 x.1.2 x.2 h

/-- **The reduction `B` of Figure 8 with its operations counted**: the output of `B` and the
count of the simulation. -/
def redBCnt (A : Adversary PK M Salt C T) (Cs L : ℕ) (pk : PK) (τ : List C) :
    PMF ((ℕ × V) × SimCount) :=
  (A pk).bind fun t =>
    (run (S.implTapeCnt Cs L pk) (withVer pk t) ((St.init, τ), SimCount.zero)).map
      fun x => ((τ.idxOf x.1.2, S.comp pk x.1.2 x.1.1.2.2), x.2.2)

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma trialCnt_proj (Cs : ℕ) (pk : PK) (m : M) (st : St PK M Salt C T) (k : SimCount) :
    (S.trialCnt Cs pk m (st, k)).map (fun y => (y.1, y.2.1)) =
      S.trial false Cs (fun _ => S.gauss) pk (S.csG5 pk) m st := by
  unfold trialCnt trial
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs
  · rw [PMF.pure_map]
  · rw [trialCore, PMF.map_bind]
    congr 1
    funext r
    rcases List.lookup (pk, r, m) st.tab with _ | c
    · simp only [csG5, PMF.map_comp]
      rfl
    · simp [PMF.pure_map]

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
lemma loopCnt_proj (Cs : ℕ) (pk : PK) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T) (k : SimCount),
      (S.loopCnt Cs pk m ℓ (st, k)).map (fun y => (y.1, y.2.1)) =
        signLoop false (S.trial false Cs (fun _ => S.gauss) pk (S.csG5 pk) m) m ℓ st := by
  intro ℓ
  induction ℓ with
  | zero => intro st k; simp [loopCnt, signLoop, PMF.pure_map]
  | succ ℓ ih =>
    intro st k
    rw [loopCnt, signLoop, ← S.trialCnt_proj, PMF.map_bind, PMF.bind_map]
    congr 1
    funext y
    simp only [Function.comp_apply, true_and]
    by_cases hok : y.2.1.ok = false
    · simp [hok, PMF.pure_map]
    · simp only [hok]
      rcases y with ⟨_ | σ, st', k'⟩
      · exact ih st' k'
      · simp [PMF.pure_map]

omit [Fintype C] [Nonempty C] [DecidableEq C] in
/-- **The counter does not change `B`'s oracles**: forgetting it gives `implTape`. -/
theorem implTapeCnt_proj (Cs L : ℕ) (pk : PK) (q : Qry PK M Salt)
    (sτ : St PK M Salt C T × List C) (k : SimCount) :
    (S.implTapeCnt Cs L pk q (sτ, k)).map (fun x => (x.1, x.2.1)) =
      S.implTape Cs L (fun _ => S.gauss) pk (S.csG5 pk) q sτ := by
  rcases sτ with ⟨st, τ⟩
  cases q with
  | sign m =>
    change PMF.map (fun x : (Salt × T) × ((St PK M Salt C T × List C) × SimCount) => (x.1, x.2.1))
        (if st.ok = false then PMF.pure (default, ((st, τ), k))
          else (S.loopCnt Cs pk m L (st, k)).map fun y => (y.1, ((y.2.1, τ), y.2.2))) =
      PMF.map (fun x : (Salt × T) × St PK M Salt C T => (x.1, (x.2, τ)))
        (if false = false ∧ st.ok = false then PMF.pure (default, st)
          else signLoop false (S.trial false Cs (fun _ => S.gauss) pk (S.csG5 pk) m) m L st)
    by_cases hok : st.ok = false
    · simp [hok, PMF.pure_map]
    · simp only [hok, Bool.true_eq_false, ↓reduceIte, and_false]
      rw [← S.loopCnt_proj Cs pk m L st k, PMF.map_comp, PMF.map_comp]
      rfl
  | hash x =>
    change PMF.map (fun x : C × ((St PK M Salt C T × List C) × SimCount) => (x.1, x.2.1))
        (hashTapeCnt st τ k x) = hashTape st τ x
    unfold hashTapeCnt hashTape
    by_cases hok : st.ok = false
    · simp [hok, PMF.pure_map]
    · simp only [hok, Bool.true_eq_false, ↓reduceIte]
      rcases List.lookup x st.tab with _ | c
      · rcases τ with _ | ⟨c, τ'⟩ <;> simp [PMF.pure_map]
      · simp [PMF.pure_map]

omit [Fintype C] [Nonempty C] in
/-- **`redBCnt` is `B`**: forgetting the counter gives `redB`. -/
theorem redBCnt_fst (A : Adversary PK M Salt C T) (Cs L : ℕ) (pk : PK) (τ : List C) :
    (S.redBCnt A Cs L pk τ).map Prod.fst = S.redB A Cs L pk τ := by
  simp only [redBCnt, redB, PMF.map_bind, PMF.map_comp]
  congr 1
  funext t
  rw [← run_proj _ _ (S.implTapeCnt_proj Cs L pk) (withVer pk t) (St.init, τ) SimCount.zero,
    PMF.map_comp]
  rfl

omit [Fintype C] [Nonempty C] in
/-- **`B` runs `A` once**: `B` samples `A`'s query tree once and runs it, followed by the
verification query, against a fixed oracle implementation, initial state and output map that
do not depend on `A`. -/
theorem redB_runs_A_once (Cs L : ℕ) (pk : PK) (τ : List C) :
    ∃ (I : Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List C))
      (s₀ : St PK M Salt C T × List C)
      (out : ((M × Salt × T) × C) × (St PK M Salt C T × List C) → ℕ × V),
      ∀ A : Adversary PK M Salt C T,
        S.redB A Cs L pk τ = (A pk).bind fun t => (run I (withVer pk t) s₀).map out :=
  ⟨_, _, _, fun _ => rfl⟩

/-! ### The count of `B` -/

/-- The invariant of `B`'s signing loop: the Gaussian count is the preimage counter `cnt`, which
is at most `C_s`, and the salt count exceeds `cnt` by at most one, and only after an abort. -/
def PCntB (Cs : ℕ) (sk : St PK M Salt C T × SimCount) : Prop :=
  sk.2.gauss = sk.1.cnt ∧ sk.1.cnt ≤ Cs ∧ sk.2.salt ≤ sk.1.cnt + 1 ∧
    (sk.1.ok = true → sk.2.salt ≤ sk.1.cnt)

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma trialCnt_PCntB (Cs : ℕ) (pk : PK) (m : M) (sk : St PK M Salt C T × SimCount)
    (h : PCntB Cs sk) (hok : sk.1.ok = true) :
    ∀ y ∈ (S.trialCnt Cs pk m sk).support,
      PCntB Cs y.2 ∧ y.2.2.tgt = sk.2.tgt ∧ y.2.2.unif = sk.2.unif := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h4 := h4 hok
  intro y hy
  unfold trialCnt at hy
  split_ifs at hy with hc
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨⟨h1, h2, by simp only; omega, fun h => by simp [St.ok] at h⟩, rfl, rfl⟩
  · rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    split at hr
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      exact ⟨⟨h1, h2, by simp only; omega, fun h => by simp [St.ok] at h⟩, rfl, rfl⟩
    · simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨s, -, rfl⟩ := hr
      refine ⟨⟨?_, ?_, ?_, fun _ => ?_⟩, rfl, rfl⟩ <;> simp only [trialOut] <;> omega

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
lemma loopCnt_PCntB (Cs : ℕ) (pk : PK) (m : M) :
    ∀ (ℓ : ℕ) (sk : St PK M Salt C T × SimCount), PCntB Cs sk → sk.1.ok = true →
      ∀ y ∈ (S.loopCnt Cs pk m ℓ sk).support,
        PCntB Cs y.2 ∧ y.2.2.tgt = sk.2.tgt ∧ y.2.2.unif = sk.2.unif := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro sk h _ y hy
    simp only [loopCnt, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨h, rfl, rfl⟩
  | succ ℓ ih =>
    intro sk h hok y hy
    rw [loopCnt, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    obtain ⟨hPz, htz, huz⟩ := S.trialCnt_PCntB Cs pk m sk h hok z hz
    by_cases hokz : z.2.1.ok = false
    · simp only [hokz, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hPz, htz, huz⟩
    · simp only [hokz, Bool.true_eq_false, ↓reduceIte] at hy
      rcases z with ⟨_ | σ, st', k'⟩
      · obtain ⟨h1, h2, h3⟩ := ih (st', k') hPz (by simpa using hokz) y hy
        exact ⟨h1, h2.trans htz, h3.trans huz⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨hPz, htz, huz⟩

/-- The invariant of a run of `B` with `qh` hash queries left: `PCntB`, at most `N - qh` targets
used, and no uniform sample. -/
def InvCntB (Cs N : ℕ) (_qs qh : ℕ) (x : (St PK M Salt C T × List C) × SimCount) : Prop :=
  PCntB Cs (x.1.1, x.2) ∧ x.2.tgt + qh ≤ N ∧ x.2.unif = 0

omit [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt]
  [Inhabited T] in
lemma hashTapeCnt_InvCntB (Cs N qs qh : ℕ) (st : St PK M Salt C T) (τ : List C) (k : SimCount)
    (h : PK × Salt × M) (hI : InvCntB Cs N qs (qh + 1) ((st, τ), k)) :
    ∀ x ∈ (hashTapeCnt st τ k h).support, InvCntB Cs N qs qh x.2 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := hI
  have hI' : InvCntB Cs N qs qh ((st, τ), k) := ⟨⟨h1, h2, h3, h4⟩, by omega, h6⟩
  intro x hx
  unfold hashTapeCnt at hx
  by_cases hok : st.ok = false
  · simp only [hok, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hI'
  · simp only [hok, Bool.true_eq_false, ↓reduceIte] at hx
    rcases hl : List.lookup h st.tab with _ | c
    · rcases τ with _ | ⟨c, τ'⟩
      · simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact hI'
      · simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨⟨h1, h2, h3, fun hok' => h4 (by simpa [St.ok] using hok')⟩,
          by dsimp only at *; omega, h6⟩
    · simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact hI'

omit [Fintype C] [Nonempty C] [DecidableEq C] in
lemma implTapeCnt_InvCntB (Cs L N : ℕ) (pk : PK) :
    ∀ q x qs qh, (Qry.isSign q = true → InvCntB Cs N (qs + 1) qh x →
        ∀ y ∈ (S.implTapeCnt Cs L pk q x).support, InvCntB Cs N qs qh y.2) ∧
      (Qry.isSign q = false → InvCntB Cs N qs (qh + 1) x →
        ∀ y ∈ (S.implTapeCnt Cs L pk q x).support, InvCntB Cs N qs qh y.2) := by
  intro q x qs qh
  rcases x with ⟨⟨st, τ⟩, k⟩
  cases q with
  | sign m =>
    refine ⟨fun _ hI y hy => ?_, fun h => by simp [Qry.isSign] at h⟩
    simp only [implTapeCnt] at hy
    by_cases hok : st.ok = false
    · simp only [hok, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact hI
    · simp only [hok, Bool.true_eq_false, ↓reduceIte, PMF.support_map, Set.mem_image] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨h1, h2, h3⟩ := S.loopCnt_PCntB Cs pk m L (st, k) hI.1 (by simpa using hok) z hz
      exact ⟨h1, by rw [h2]; exact hI.2.1, by rw [h3]; exact hI.2.2⟩
  | hash h =>
    exact ⟨fun h' => by simp [Qry.isSign] at h', fun _ hI y hy =>
      hashTapeCnt_InvCntB Cs N qs qh st τ k h hI y hy⟩

/-- **The count of `B` (formal content of `t_B ≈ t_A` in Theorems 1 and 2).** Lean does not
model time steps. `B` runs `A` once (`redB_runs_A_once`), and `redBCnt` is `B` with its sampling
operations counted (`redBCnt_fst`). For an adversary with at most `Q_s` signing and `Q_H` hash
queries, on every run `B`'s simulation samples at most `C_s` Gaussian vectors `s ← D_{R,s}`
(in place of the `PreSmp` calls of the real signing oracle) and at most `C_s + 1` salts, uses
at most `Q_H + 1` of its R-ISIS targets and samples no uniform random oracle value. -/
theorem redB_cost (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) (pk : PK) (τ : List C) :
    (S.redBCnt A Cs L pk τ).map Prod.fst = S.redB A Cs L pk τ ∧
      ∀ y ∈ (S.redBCnt A Cs L pk τ).support,
        y.2.gauss ≤ Cs ∧ y.2.salt ≤ Cs + 1 ∧ y.2.tgt ≤ QH + 1 ∧ y.2.unif = 0 := by
  refine ⟨S.redBCnt_fst A Cs L pk τ, fun y hy => ?_⟩
  simp only [redBCnt, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨t, ht, x, hx, rfl⟩ := hy
  have hinv := run_support_budget Qry.isSign (S.implTapeCnt Cs L pk) (InvCntB Cs (QH + 1))
    (fun _ _ _ _ _ _ hh h => ⟨h.1, by have := h.2.1; omega, h.2.2⟩)
    (fun q x qs qh => (S.implTapeCnt_InvCntB Cs L (QH + 1) pk q x qs qh).1)
    (fun q x qs qh => (S.implTapeCnt_InvCntB Cs L (QH + 1) pk q x qs qh).2)
    (bounded_withVer pk (hA pk t ((PMF.mem_support_iff _ _).1 ht)))
    ((St.init, τ), SimCount.zero)
    ⟨⟨rfl, Nat.zero_le _, Nat.zero_le _, fun _ => by simp [SimCount.zero, St.init]⟩,
      by simp [SimCount.zero], rfl⟩ x hx
  obtain ⟨⟨h1, h2, h3, -⟩, h5, h6⟩ := hinv
  dsimp only at *
  exact ⟨h1 ▸ h2, by omega, by omega, h6⟩

/-! ### The reduction `C` of Figure 10 with its operations counted -/

section RedC

/-- `C`'s random oracle (`hashLazy`) with the fresh uniform values counted. -/
def hashLazyCnt (st : St PK M Salt C T) (x : PK × Salt × M) (k : SimCount) :
    PMF (C × (St PK M Salt C T × SimCount)) :=
  match List.lookup x st.tab with
  | some c => PMF.pure (c, (st, k))
  | none => (PMF.uniformOfFintype C).map fun c =>
      (c, ({ st with tab := (x, c) :: st.tab, nh := st.nh + 1 }, { k with unif := k.unif + 1 }))

/-- **The oracles of `C` with a counter.** A signing query counts its salt and its target. -/
def implCCnt (pk : PK) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) ((St PK M Salt C T × List (C × V)) × SimCount) :=
  fun q x =>
  match q with
  | .sign m =>
    match x.1.2 with
    | [] => PMF.pure (default, x)
    | e :: τ' => (PMF.uniformOfFintype Salt).map fun r =>
        ((r, S.proj e.2), ((S.progC pk m x.1.1 r e, τ'),
          { x.2 with salt := x.2.salt + 1, tgt := x.2.tgt + 1 }))
  | .hash h => (hashLazyCnt x.1.1 h x.2).map fun y => (y.1, ((y.2.1, x.1.2), y.2.2))

open Classical in
/-- **The reduction `C` of Figure 10 with its operations counted**: the output of `C` and the
count of the simulation. -/
def redCCnt (A : Adversary PK M Salt C T) (pk : PK) (τ : List (C × V)) :
    PMF ((ℕ × V) × SimCount) :=
  (A pk).bind fun t =>
    (run (S.implCCnt pk) (withVer pk t) ((St.init, τ), SimCount.zero)).map fun x =>
      ((τ.findIdx fun e => decide (e.1 = x.1.2 ∧ e.2 ≠ S.comp pk x.1.2 x.1.1.2.2),
        S.comp pk x.1.2 x.1.1.2.2), x.2.2)

omit [DecidableEq C] in
/-- **The counter does not change `C`'s oracles**: forgetting it gives `implC`. -/
theorem implCCnt_proj (pk : PK) (q : Qry PK M Salt) (sτ : St PK M Salt C T × List (C × V))
    (k : SimCount) :
    (S.implCCnt pk q (sτ, k)).map (fun x => (x.1, x.2.1)) = S.implC pk q sτ := by
  rcases sτ with ⟨st, τ⟩
  cases q with
  | sign m =>
    rcases τ with _ | ⟨e, τ'⟩
    · simp [implCCnt, implC, PMF.pure_map]
    · simp only [implCCnt, implC, PMF.map_comp]
      rfl
  | hash x =>
    simp only [implCCnt, implC, hashLazyCnt, hashLazy, PMF.map_comp]
    rcases List.lookup x st.tab with _ | c
    · simp only [PMF.map_comp]; rfl
    · simp [PMF.pure_map]

/-- **`redCCnt` is `C`**: forgetting the counter gives `redC`. -/
theorem redCCnt_fst (A : Adversary PK M Salt C T) (pk : PK) (τ : List (C × V)) :
    (S.redCCnt A pk τ).map Prod.fst = S.redC A pk τ := by
  simp only [redCCnt, redC, PMF.map_bind, PMF.map_comp]
  congr 1
  funext t
  rw [← run_proj _ _ (S.implCCnt_proj pk) (withVer pk t) (St.init, τ) SimCount.zero,
    PMF.map_comp]
  rfl

/-- **`C` runs `A` once**: `C` samples `A`'s query tree once and runs it, followed by the
verification query, against a fixed oracle implementation, initial state and output map that
do not depend on `A`. -/
theorem redC_runs_A_once (pk : PK) (τ : List (C × V)) :
    ∃ (I : Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List (C × V)))
      (s₀ : St PK M Salt C T × List (C × V))
      (out : ((M × Salt × T) × C) × (St PK M Salt C T × List (C × V)) → ℕ × V),
      ∀ A : Adversary PK M Salt C T,
        S.redC A pk τ = (A pk).bind fun t => (run I (withVer pk t) s₀).map out :=
  ⟨_, _, _, fun _ => rfl⟩

/-- The invariant of a run of `C` with `qs` signing and `qh` hash queries left: no Gaussian
sample, at most `Q_s - qs` salts and targets used, at most `N - qh` uniform values. -/
def InvCntC (Qs N : ℕ) (qs qh : ℕ) (x : (St PK M Salt C T × List (C × V)) × SimCount) : Prop :=
  x.2.gauss = 0 ∧ x.2.salt + qs ≤ Qs ∧ x.2.tgt + qs ≤ Qs ∧ x.2.unif + qh ≤ N

omit [DecidableEq C] in
lemma implCCnt_InvCntC (Qs N : ℕ) (pk : PK) :
    ∀ q x qs qh, (Qry.isSign q = true → InvCntC Qs N (qs + 1) qh x →
        ∀ y ∈ (S.implCCnt pk q x).support, InvCntC Qs N qs qh y.2) ∧
      (Qry.isSign q = false → InvCntC Qs N qs (qh + 1) x →
        ∀ y ∈ (S.implCCnt pk q x).support, InvCntC Qs N qs qh y.2) := by
  intro q x qs qh
  rcases x with ⟨⟨st, τ⟩, k⟩
  cases q with
  | sign m =>
    refine ⟨fun _ hI y hy => ?_, fun h => by simp [Qry.isSign] at h⟩
    obtain ⟨h1, h2, h3, h4⟩ := hI
    rcases τ with _ | ⟨e, τ'⟩
    · simp only [implCCnt, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only at * <;> omega
    · simp only [implCCnt, PMF.support_map, Set.mem_image] at hy
      obtain ⟨r, -, rfl⟩ := hy
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only at * <;> omega
  | hash h =>
    refine ⟨fun h' => by simp [Qry.isSign] at h', fun _ hI y hy => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hI
    simp only [implCCnt, PMF.support_map, Set.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    unfold hashLazyCnt at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only at * <;> omega
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨c, -, rfl⟩ := hz
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only at * <;> omega

/-- **The count of `C` (formal content of `t_C ≈ t_A` in Theorem 2).** Lean does not model
time steps. `C` runs `A` once (`redC_runs_A_once`), and `redCCnt` is `C` with its sampling
operations counted (`redCCnt_fst`). For an adversary with at most `Q_s` signing and `Q_H` hash
queries, on every run `C`'s simulation samples no Gaussian vector and at most `Q_s` salts,
uses at most `Q_s` of its R-SPISIS samples and samples at most `Q_H + 1` uniform random oracle
values. -/
theorem redC_cost (A : Adversary PK M Salt C T) (Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) (pk : PK) (τ : List (C × V)) :
    (S.redCCnt A pk τ).map Prod.fst = S.redC A pk τ ∧
      ∀ y ∈ (S.redCCnt A pk τ).support,
        y.2.gauss = 0 ∧ y.2.salt ≤ Qs ∧ y.2.tgt ≤ Qs ∧ y.2.unif ≤ QH + 1 := by
  refine ⟨S.redCCnt_fst A pk τ, fun y hy => ?_⟩
  simp only [redCCnt, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨t, ht, x, hx, rfl⟩ := hy
  have hinv := run_support_budget Qry.isSign (S.implCCnt pk) (InvCntC Qs (QH + 1))
    (fun _ _ _ _ _ hs hh h => ⟨h.1, by have := h.2.1; omega, by have := h.2.2.1; omega,
      by have := h.2.2.2; omega⟩)
    (fun q x qs qh => (S.implCCnt_InvCntC Qs (QH + 1) pk q x qs qh).1)
    (fun q x qs qh => (S.implCCnt_InvCntC Qs (QH + 1) pk q x qs qh).2)
    (bounded_withVer pk (hA pk t ((PMF.mem_support_iff _ _).1 ht)))
    ((St.init, τ), SimCount.zero)
    ⟨rfl, by simp [SimCount.zero], by simp [SimCount.zero], by simp [SimCount.zero]⟩ x hx
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  exact ⟨h1, by omega, by omega, by omega⟩

end RedC

end Scheme

end Falcon
