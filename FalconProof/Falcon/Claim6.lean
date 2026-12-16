import FalconProof.Falcon.Reduction

/-!
# Claim 6: from `G₅` to `(Q_H + 1)`-R-ISIS

* `isisGame`: the game `t-R-ISIS` of Figure 5: `(·, h) ← TpdGen`, `t` uniform targets
  `c₁, …, c_t`; the adversary outputs `(j, (u, v))` and wins iff `u + h·v = c_j` and
  `‖(u, v)‖ ≤ β`.
* `redB`: the reduction of Figure 8. It runs the forger against `G₅`'s oracles. Signing uses
  only Gaussian sampling (no secret key), and fresh RO answers are taken from the challenge
  targets. It outputs the index of `c*` among the targets together with `(s₁*, s₂*)`.
* `redB_eq`: `B` does not depend on the cap `L > C_s` of the signing loop: in dead mode every
  repetition that does not abort increments the preimage counter, so the loop aborts on the
  budget `C_s` before it reaches the cap. `limsup_redB` is the consequence for bounds that
  depend on `L` only through `B`; `game_false_eq` is the same fact for `G₂`–`G₅` of Theorem 1.
* `claim6_run`: in a run of `B`'s simulation that does not abort, the challenge RO output
  `c* = H(h, r*, m*)` is one of `B`'s targets or was programmed during a signing query.
* `Thm1.game5`: the game `G₅` of Theorem 1.
* `claim6`: `Pr[G₅ ⇒ 1] ≤ Adv^{(Q_H+1)-R-ISIS}(B)`. A point programmed during a signing query
  for `m` is followed by recording `m` as signed (`implTape_progInv`), so the freshness
  condition `(m*, ·) ∉ Q` excludes the second case.
* `claim6_star`: Claim 6 for the `UF-CMA⋆` winning event of Remark 1, by the same proof with
  "`H(h, r*, m*)` was not programmed during a signing query" in place of `(m*, ·) ∉ Q`.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St OC

/-! ### Query bounds for composed trees -/

lemma OC.Bounded.bind {Q : Type} {R : Q → Type} {α β : Type} {isA : Q → Bool}
    {f : α → OC Q R β} {qs' qh' : ℕ} (hf : ∀ a, Bounded isA qs' qh' (f a)) :
    ∀ {qs qh : ℕ} {t : OC Q R α}, Bounded isA qs qh t →
      Bounded isA (qs + qs') (qh + qh') (t.bind f) := by
  intro qs qh t ht
  induction ht with
  | ret qs qh a => exact .mono (hf a) (by omega) (by omega)
  | @queryA qs qh q k hq _ ih =>
    rw [show qs + 1 + qs' = (qs + qs') + 1 by omega]
    exact .queryA q _ hq ih
  | @queryB qs qh q k hq _ ih =>
    rw [show qh + 1 + qh' = (qh + qh') + 1 by omega]
    exact .queryB q _ hq ih
  | mono _ hs hh ih => exact .mono ih (by omega) (by omega)

/-- Appending the verification query costs one hash query. -/
lemma bounded_withVer (pk : PK) {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)}
    (ht : Bounded Qry.isSign Qs QH t) : Bounded Qry.isSign Qs (QH + 1) (Scheme.withVer pk t) := by
  have := OC.Bounded.bind (qs' := 0) (qh' := 1)
    (f := fun o : M × Salt × T => (OC.query (Qry.hash (pk, o.2.1, o.1)) fun c => OC.ret (o, c) :
      OC (Qry PK M Salt) (Ans PK M Salt C T) ((M × Salt × T) × C)))
    (fun o => .queryB _ _ rfl fun c => .ret 0 0 _) ht
  simpa [Scheme.withVer] using this

/-! ### The R-ISIS game and the reduction -/

lemma lookup_mem {K W : Type} [BEq K] [LawfulBEq K] {k : K} {w : W} :
    ∀ {l : List (K × W)}, List.lookup k l = some w → (k, w) ∈ l
  | [], h => by simp at h
  | (k', w') :: l, h => by
    rw [List.lookup_cons] at h
    cases hk : k == k' with
    | true =>
      rw [hk] at h
      cases h
      rw [eq_of_beq hk]
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- The game `t-R-ISIS_{q,α,β}` (Definition 10, Figure 5). -/
def isisGame (N : ℕ) (B : PK → List C → PMF (ℕ × V)) : PMF (PK × List C × (ℕ × V)) :=
  S.gen.bind fun k => (listUniform C N).bind fun τ => (B k.2 τ).map fun o => (k.2, τ, o)

/-- `u + h·v = c_j` and `‖(u, v)‖ ≤ β`. -/
def IsisWin (y : PK × List C × (ℕ × V)) : Prop :=
  ∃ h : y.2.2.1 < y.2.1.length, S.f y.1 y.2.2.2 = y.2.1[y.2.2.1] ∧ S.short y.2.2.2 = true

/-- `Adv^{t-R-ISIS}(B)`. -/
def advISIS (N : ℕ) (B : PK → List C → PMF (ℕ × V)) : ℝ≥0∞ :=
  (S.isisGame N B).toOuterMeasure {y | S.IsisWin y}

/-- The `G₅` sampler: `s ← D_{R,s}`, `c := f_h(s)`. -/
def csG5 (pk : PK) : PMF (C × V) := S.gauss.map fun s => (S.f pk s, s)

namespace Thm1

/-- **The game `G₅` of Theorem 1** (`simulate`, Figure 7): `H'` samples `(s₁, s₂) ← D_{R,s}` and
sets `c := s₁ + s₂·h mod q`, and the signing oracle outputs that `(s₁, s₂)`. -/
def game5 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.game A false Cs L (fun _ pk => S.csG5 pk) hashLazy

end Thm1

/-- **The reduction `B` of Figure 8.** -/
def redB (A : Adversary PK M Salt C T) (Cs L : ℕ) (pk : PK) (τ : List C) : PMF (ℕ × V) :=
  (A pk).bind fun t =>
    (run (S.implTape Cs L (fun _ => S.gauss) pk (S.csG5 pk)) (withVer pk t) (St.init, τ)).map
      fun x => (τ.idxOf x.1.2, S.comp pk x.1.2 x.1.1.2.2)

/-- Binding with continuations that agree on the support. -/
lemma _root_.Falcon.PMF.bind_congr_support {β γ : Type} (P : PMF β) {k k' : β → PMF γ}
    (h : ∀ y ∈ P.support, k y = k' y) : P.bind k = P.bind k' := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy : P y = 0
  · simp [hy]
  · rw [h y ((PMF.mem_support_iff _ _).2 hy)]

/-! ### The reduction does not depend on the cap -/

omit [DecidableEq C] [Fintype C] [Nonempty C] [Inhabited C] in
/-- In dead mode, a repetition that does not abort starts below the budget and increments the
preimage counter. -/
lemma trial_false_alive (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) :
    ∀ y ∈ (S.trial false Cs pre pk cs m st).support, y.2.ok = true →
      st.cnt < Cs ∧ y.2.cnt = st.cnt + 1 := by
  intro y hy hok
  unfold trial at hy
  simp only [Bool.false_eq_true, ↓reduceIte] at hy
  split_ifs at hy with hC
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; simp [St.ok] at hok
  · unfold trialCore at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    split at hr
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr; simp [St.ok] at hok
    · simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨cv, -, rfl⟩ := hr
      exact ⟨by omega, rfl⟩

omit [DecidableEq C] [Fintype C] [Nonempty C] [Inhabited C] in
/-- In dead mode, one more repetition does not change the loop once the cap exceeds the
remaining budget. -/
lemma signLoop_false_succ (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), Cs < ℓ + 1 + st.cnt →
      signLoop false (S.trial false Cs pre pk cs m) m (ℓ + 1) st =
        signLoop false (S.trial false Cs pre pk cs m) m (ℓ + 2) st := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro st h
    rw [signLoop, signLoop]
    refine PMF.bind_congr_support _ fun y hy => ?_
    by_cases hok : y.2.ok = false
    · simp [hok]
    · have hok' : y.2.ok = true := by simpa using hok
      have := S.trial_false_alive Cs pre pk cs m st y hy hok'
      omega
  | succ ℓ ih =>
    intro st h
    rw [signLoop, signLoop]
    refine PMF.bind_congr_support _ fun y hy => ?_
    by_cases hok : y.2.ok = false
    · simp [hok]
    · have hok' : y.2.ok = true := by simpa using hok
      obtain ⟨-, hcnt⟩ := S.trial_false_alive Cs pre pk cs m st y hy hok'
      simp only [hok]
      rcases y with ⟨_ | σ, st'⟩
      · exact ih st' (by simp only at hcnt; omega)
      · rfl

omit [DecidableEq C] [Fintype C] [Nonempty C] [Inhabited C] in
lemma signLoop_false_eq (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) {L : ℕ} (hL : Cs < L) :
    signLoop false (S.trial false Cs pre pk cs m) m L st =
      signLoop false (S.trial false Cs pre pk cs m) m (Cs + 1) st := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  have hℓ : Cs ≤ ℓ := by omega
  induction ℓ, hℓ using Nat.le_induction with
  | base => rfl
  | succ ℓ hℓ ih =>
    rw [← ih (by omega)]
    exact (S.signLoop_false_succ Cs pre pk cs m ℓ st (by omega)).symm

omit [DecidableEq C] [Fintype C] [Nonempty C] in
/-- **The dead-mode oracles do not depend on the cap `L > C_s`.** -/
theorem impl_false_eq (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T)) {L : ℕ}
    (hL : Cs < L) :
    S.impl false Cs L pre pk cs hashF = S.impl false Cs (Cs + 1) pre pk cs hashF := by
  funext q st
  cases q with
  | sign m =>
    change S.signImpl false Cs L pre pk cs st m = S.signImpl false Cs (Cs + 1) pre pk cs st m
    unfold signImpl
    split_ifs
    · rfl
    · exact S.signLoop_false_eq Cs pre pk cs m st hL
  | hash x => rfl

omit [DecidableEq C] in
/-- The games `G₂`–`G₅` of Theorem 1 do not depend on the cap `L > C_s`. -/
theorem game_false_eq (A : Adversary PK M Salt C T) (Cs : ℕ) (cs : SK → PK → PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T)) {L : ℕ}
    (hL : Cs < L) :
    S.game A false Cs L cs hashF = S.game A false Cs (Cs + 1) cs hashF := by
  have h := fun pre pk cs => S.impl_false_eq (M := M) (T := T) Cs pre pk cs hashF hL
  simp only [game, h]

/-- **The reduction `B` of Figure 8 does not depend on the cap `L > C_s`.** -/
theorem redB_eq (A : Adversary PK M Salt C T) (Cs : ℕ) {L : ℕ} (hL : Cs < L) :
    S.redB A Cs L = S.redB A Cs (Cs + 1) := by
  have h : S.implTape (M := M) (T := T) Cs L (fun _ => S.gauss) =
      S.implTape Cs (Cs + 1) (fun _ => S.gauss) := by
    funext pk cs q sτ
    cases q with
    | sign m =>
      change (S.signImpl false Cs L _ pk cs sτ.1 m).map _ =
        (S.signImpl false Cs (Cs + 1) _ pk cs sτ.1 m).map _
      unfold signImpl
      split_ifs
      · rfl
      · rw [S.signLoop_false_eq Cs _ pk cs m sτ.1 hL]
    | hash x => rfl
  funext pk τ
  simp only [redB, h]

/-- **A bound that depends on the cap only through the reduction `B`** has, as `L` tends to
infinity, the limit superior of its value at `B := redB A Cs (Cs + 1)`. -/
theorem limsup_redB (A : Adversary PK M Salt C T) (Cs : ℕ)
    (F : (PK → List C → PMF (ℕ × V)) → ℝ≥0∞) :
    Filter.limsup (fun L => F (S.redB A Cs L)) Filter.atTop = F (S.redB A Cs (Cs + 1)) := by
  rw [Filter.limsup_congr ((Filter.eventually_gt_atTop Cs).mono fun L hL => by
    rw [S.redB_eq A Cs hL]), Filter.limsup_const]

/-! ### The support invariant -/

/-- Every RO entry was created by a signing trial or carries one of the targets `τ₀`; the
remaining tape is part of `τ₀` and long enough for `qh + 1` more fresh queries. -/
def TapeInv (τ₀ : List C) (qh : ℕ) (sτ : St PK M Salt C T × List C) : Prop :=
  sτ.1.ok = true → qh + 1 ≤ sτ.2.length ∧ (∀ c ∈ sτ.2, c ∈ τ₀) ∧
    ∀ e ∈ sτ.1.tab, e.1 ∈ sτ.1.prog ∨ e.2 ∈ τ₀

lemma TapeInv.mono {τ₀ : List C} {qh qh' : ℕ} {sτ : St PK M Salt C T × List C}
    (h : TapeInv τ₀ qh' sτ) (hq : qh ≤ qh') : TapeInv τ₀ qh sτ := fun hok =>
  ⟨by have := (h hok).1; omega, (h hok).2.1, (h hok).2.2⟩

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
/-- Alive outcomes of a dead-mode signing call: every new RO entry is a signing-created point. -/
lemma signImpl_alive (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (st : St PK M Salt C T) (m : M) :
    ∀ x ∈ (S.signImpl false Cs L pre pk cs st m).support, x.2.ok = true →
      st.ok = true ∧ (∀ e ∈ x.2.tab, e ∈ st.tab ∨ e.1 ∈ x.2.prog) ∧
        ∀ p ∈ st.prog, p ∈ x.2.prog := by
  -- one trial: new entries are recorded in `prog`, and `prog` only grows
  have htr : ∀ st' : St PK M Salt C T, ∀ y ∈ (S.trial false Cs pre pk cs m st').support,
      (∀ e ∈ y.2.tab, e ∈ st'.tab ∨ e.1 ∈ y.2.prog) ∧ ∀ p ∈ st'.prog, p ∈ y.2.prog := by
    intro st' y hy
    unfold trial at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    split_ifs at hy
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      exact ⟨fun e he => Or.inl he, fun p hp => hp⟩
    · unfold trialCore at hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨r, -, hr⟩ := hy
      split at hr
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hr
        subst hr; exact ⟨fun e he => Or.inl he, fun p hp => hp⟩
      · simp only [PMF.support_map, Set.mem_image] at hr
        obtain ⟨cv, -, rfl⟩ := hr
        refine ⟨fun e he => ?_, fun p hp => List.mem_cons_of_mem _ hp⟩
        simp only [trialOut, List.mem_cons] at he
        rcases he with rfl | he
        · exact Or.inr List.mem_cons_self
        · exact Or.inl he
  have hloop : ∀ (ℓ : ℕ) (st' : St PK M Salt C T),
      ∀ x ∈ (signLoop false (S.trial false Cs pre pk cs m) m ℓ st').support, x.2.ok = true →
        (∀ e ∈ x.2.tab, e ∈ st'.tab ∨ e.1 ∈ x.2.prog) ∧ ∀ p ∈ st'.prog, p ∈ x.2.prog := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro st' x hx _
      simp only [signLoop, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      exact ⟨fun e he => Or.inl he, fun p hp => hp⟩
    | succ ℓ ih =>
      intro st' x hx hok
      simp only [signLoop, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      obtain ⟨htab, hprog⟩ := htr st' y hy
      split_ifs at hx with hdead
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
        simp_all
      · split at hx
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
          exact ⟨htab, hprog⟩
        · obtain ⟨h1, h2⟩ := ih y.2 x hx hok
          refine ⟨fun e he => ?_, fun p hp => h2 p (hprog p hp)⟩
          rcases h1 e he with h | h
          · rcases htab e h with h' | h'
            · exact Or.inl h'
            · exact Or.inr (h2 _ h')
          · exact Or.inr h
  intro x hx hok
  unfold signImpl at hx
  split_ifs at hx with hdead
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
    simp_all
  · have hst : st.ok = true := by simpa using hdead
    exact ⟨hst, hloop L st x hx hok⟩

omit [Fintype C] [Nonempty C] [DecidableEq C] in
lemma hashTape_support (st : St PK M Salt C T) (τ : List C) (x : PK × Salt × M) :
    ∀ y ∈ (hashTape st τ x).support,
      (st.ok = false ∧ y = (default, (st, τ))) ∨
      (st.ok = true ∧ List.lookup x st.tab = some y.1 ∧ y.2 = (st, τ)) ∨
      (st.ok = true ∧ List.lookup x st.tab = none ∧ τ = [] ∧ y = (default, (st, τ))) ∨
      (st.ok = true ∧ List.lookup x st.tab = none ∧ ∃ τ', τ = y.1 :: τ' ∧
        y.2 = ({ st with tab := (x, y.1) :: st.tab, nh := st.nh + 1 }, τ')) := by
  intro y hy
  unfold hashTape at hy
  by_cases hst : st.ok = false
  · simp only [hst, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inl ⟨hst, hy⟩
  · have hst' : st.ok = true := by simpa using hst
    simp only [hst', Bool.true_eq_false, ↓reduceIte] at hy
    rcases hl : List.lookup x st.tab with _ | c
    · simp only [hl] at hy
      rcases τ with _ | ⟨c, τ'⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        exact Or.inr (Or.inr (Or.inl ⟨hst', rfl, rfl, hy⟩))
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
        exact Or.inr (Or.inr (Or.inr ⟨hst', rfl, τ', rfl, rfl⟩))
    · simp only [hl, PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy
      exact Or.inr (Or.inl ⟨hst', rfl, rfl⟩)

/-- The invariant holds at the end of every bounded run. -/
theorem tapeInv_run (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (τ₀ : List C)
    {α : Type} {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α}
    (ht : Bounded Qry.isSign qs qh t) (sτ : St PK M Salt C T × List C)
    (h₀ : TapeInv τ₀ qh sτ) :
    ∀ y ∈ (run (S.implTape Cs L pre pk cs) t sτ).support, TapeInv τ₀ 0 y.2 := by
  classical
  have key := prob_run_le Qry.isSign (S.implTape Cs L pre pk cs) (fun sτ => ¬ TapeInv τ₀ 0 sτ)
    (fun _ qh sτ => if TapeInv τ₀ qh sτ then 0 else 1)
    (fun qs qh qs' qh' sτ _ hh => by
      by_cases h : TapeInv τ₀ qh' sτ
      · simp [h, h.mono hh]
      · simp [h]; split_ifs <;> simp)
    (fun qs qh sτ h => by
      have : ¬ TapeInv τ₀ qh sτ := fun h' => h (h'.mono (Nat.zero_le _))
      simp [this])
    ?_ ?_ ht sτ
  · simp only [h₀, ↓reduceIte, nonpos_iff_eq_zero] at key
    rw [PMF.toOuterMeasure_apply_eq_zero_iff] at key
    intro y hy
    by_contra hy'
    exact Set.disjoint_left.1 key hy hy'
  · -- signing calls preserve the invariant
    intro q sτ qs qh hq
    cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      by_cases hI : TapeInv τ₀ qh sτ
      · simp only [hI, ↓reduceIte]
        refine le_of_eq (ENNReal.tsum_eq_zero.2 fun x => ?_)
        by_cases hx : S.implTape Cs L pre pk cs (Qry.sign m) sτ x = 0
        · simp [hx]
        · have hx' : x ∈ (S.implTape Cs L pre pk cs (Qry.sign m) sτ).support :=
            (PMF.mem_support_iff _ _).2 hx
          change x ∈ ((S.signImpl false Cs L pre pk cs sτ.1 m).map
            fun y => (y.1, (y.2, sτ.2))).support at hx'
          rw [PMF.support_map] at hx'
          obtain ⟨y, hy, rfl⟩ := hx'
          have hinv : TapeInv τ₀ qh (y.2, sτ.2) := by
            intro hok
            obtain ⟨hst, htab, hprog⟩ := S.signImpl_alive Cs L pre pk cs sτ.1 m y hy hok
            obtain ⟨h1, h2, h3⟩ := hI hst
            refine ⟨h1, h2, fun e he => ?_⟩
            rcases htab e he with he' | he'
            · rcases h3 e he' with h | h
              · exact Or.inl (hprog _ h)
              · exact Or.inr h
            · exact Or.inl he'
          simp [hinv]
      · simp only [hI, ↓reduceIte]
        exact tsum_mul_le_of_le _ fun x _ => by split_ifs <;> simp
  · -- hash calls preserve the invariant
    intro q sτ qs qh hq
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x =>
      by_cases hI : TapeInv τ₀ (qh + 1) sτ
      · simp only [hI, ↓reduceIte]
        refine le_of_eq (ENNReal.tsum_eq_zero.2 fun y => ?_)
        by_cases hy : S.implTape Cs L pre pk cs (Qry.hash x) sτ y = 0
        · simp [hy]
        · have hy' : y ∈ (hashTape sτ.1 sτ.2 x).support := (PMF.mem_support_iff _ _).2 hy
          have hinv : TapeInv τ₀ qh y.2 := by
            rcases hashTape_support sτ.1 sτ.2 x y hy' with
              ⟨hst, rfl⟩ | ⟨hst, -, hy2⟩ | ⟨hst, -, hτ, -⟩ | ⟨hst, -, τ', hτ, hy2⟩
            · intro hok; simp [hst] at hok
            · rw [hy2]; exact hI.mono (Nat.le_succ qh)
            · have := (hI hst).1; rw [hτ] at this; simp at this
            · intro _
              obtain ⟨h1, h2, h3⟩ := hI hst
              rw [hτ] at h1 h2
              rw [hy2]
              refine ⟨by simpa using h1, fun c hc => h2 c (List.mem_cons_of_mem _ hc),
                fun e he => ?_⟩
              simp only [List.mem_cons] at he
              rcases he with rfl | he
              · exact Or.inr (h2 _ List.mem_cons_self)
              · exact h3 e he
          simp [hinv]
      · simp only [hI, ↓reduceIte]
        exact tsum_mul_le_of_le _ fun x _ => by split_ifs <;> simp

/-! ### Claim 6 -/

/-- Decomposing a game probability over the key and the adversary's coins. -/
lemma game_prob (A : Adversary PK M Salt C T) (ghost : Bool) (Cs L : ℕ)
    (cs : SK → PK → PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T))
    (E : Outcome PK M Salt C T → Prop) :
    (S.game A ghost Cs L cs hashF).toOuterMeasure {x | E x} =
      ∑' k, S.gen k * ∑' t, (A k.2) t *
        (run (S.impl ghost Cs L (S.preSmp k.1) k.2 (cs k.1 k.2) hashF) (withVer k.2 t)
          St.init).toOuterMeasure {x | E (k.2, x)} := by
  simp only [game, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

/-- Dead-mode games never call the preimage sampler on an existing RO point. -/
theorem impl_false_pre (Cs L : ℕ) (pre₁ pre₂ : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T)) :
    S.impl false Cs L pre₁ pk cs hashF = S.impl false Cs L pre₂ pk cs hashF := by
  have htr : ∀ m, S.trial false Cs pre₁ pk cs m = S.trial false Cs pre₂ pk cs m := by
    intro m; funext st
    simp [trial, trialCore]
  funext q st
  cases q with
  | sign m =>
    change S.signImpl false Cs L pre₁ pk cs st m = S.signImpl false Cs L pre₂ pk cs st m
    simp only [signImpl, htr]
  | hash x => rfl

/-- **`B` simulates `G₅`.** `B` answers fresh RO queries with its targets and signs with
`G₅`'s oracles, which need no secret key. If every winning run of this simulation yields an
R-ISIS solution, then `Pr[G₅ ⇒ 1] ≤ Adv^{(Q_H+1)-R-ISIS}(B)`. -/
theorem prob_G5_le_advISIS (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (E : Outcome PK M Salt C T → Prop)
    (hE : ∀ pk t, Bounded Qry.isSign Qs QH t → ∀ τ₀ : List C, τ₀.length = QH + 1 →
      ∀ x ∈ (run (S.implTape Cs L (fun _ => S.gauss) pk (S.csG5 pk)) (withVer pk t)
        (St.init, τ₀)).support, E (pk, (x.1, x.2.1)) → x.2.1.ok = true →
          S.IsisWin (pk, τ₀, (τ₀.idxOf x.1.2, S.comp pk x.1.2 x.1.1.2.2))) :
    (S.game A false Cs L (fun _ pk => S.csG5 pk) hashLazy).toOuterMeasure
        {x | E x ∧ x.2.2.ok = true} ≤ S.advISIS (QH + 1) (S.redB A Cs L) := by
  rw [game_prob]
  simp only [advISIS, isisGame, redB, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right ?_ _
  -- replace the lazy RO by the target tape
  have hrun : ∀ t, (A k.2) t ≠ 0 →
      run (S.impl false Cs L (S.preSmp k.1) k.2 (S.csG5 k.2) hashLazy) (withVer k.2 t) St.init =
        (listUniform C (QH + 1)).bind fun τ =>
          (run (S.implTape Cs L (fun _ => S.gauss) k.2 (S.csG5 k.2)) (withVer k.2 t)
            (St.init, τ)).map fun x => (x.1, x.2.1) := by
    intro t ht
    rw [S.impl_false_pre Cs L (S.preSmp k.1) (fun _ => S.gauss)]
    exact (S.tape_run_eq Cs L _ k.2 _ (bounded_withVer k.2 (hA k.2 t ht)) St.init (QH + 1)
      le_rfl).symm
  calc ∑' t, (A k.2) t *
        (run (S.impl false Cs L (S.preSmp k.1) k.2 (S.csG5 k.2) hashLazy) (withVer k.2 t)
          St.init).toOuterMeasure {x | E (k.2, x) ∧ (k.2, x).2.2.ok = true}
      = ∑' t, (A k.2) t * ∑' τ, (listUniform C (QH + 1)) τ *
          (run (S.implTape Cs L (fun _ => S.gauss) k.2 (S.csG5 k.2)) (withVer k.2 t)
            (St.init, τ)).toOuterMeasure {x | E (k.2, (x.1, x.2.1)) ∧ x.2.1.ok = true} := by
        refine tsum_congr fun t => ?_
        by_cases ht : (A k.2) t = 0
        · simp [ht]
        · rw [hrun t ht, PMF.toOuterMeasure_bind_apply]
          simp only [PMF.toOuterMeasure_map_apply]
          rfl
    _ ≤ ∑' t, (A k.2) t * ∑' τ, (listUniform C (QH + 1)) τ *
          (run (S.implTape Cs L (fun _ => S.gauss) k.2 (S.csG5 k.2)) (withVer k.2 t)
            (St.init, τ)).toOuterMeasure
            {x | S.IsisWin (k.2, τ, (τ.idxOf x.1.2, S.comp k.2 x.1.2 x.1.1.2.2))} := by
        refine ENNReal.tsum_le_tsum fun t => ?_
        by_cases ht : (A k.2) t = 0
        · simp [ht]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun τ => ?_) _
        by_cases hτ : (listUniform C (QH + 1)) τ = 0
        · simp [hτ]
        refine mul_le_mul_right ?_ _
        exact PMF.toOuterMeasure_mono _ fun x ⟨⟨hwin, hok⟩, hsupp⟩ =>
          hE k.2 t (hA k.2 t ht) τ (length_of_mem_listUniform ((PMF.mem_support_iff _ _).2 hτ))
            x hsupp hwin hok
    _ = ∑' τ, (listUniform C (QH + 1)) τ * ∑' t, (A k.2) t *
          (run (S.implTape Cs L (fun _ => S.gauss) k.2 (S.csG5 k.2)) (withVer k.2 t)
            (St.init, τ)).toOuterMeasure
            {x | S.IsisWin (k.2, τ, (τ.idxOf x.1.2, S.comp k.2 x.1.2 x.1.1.2.2))} := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun τ => tsum_congr fun t => by ring
    _ = _ := rfl

/-- **Claim 6, run level.** In a run of `B`'s simulation of `G₅` that does not abort, the
challenge RO output `c* = H(h, r*, m*)` is one of `B`'s targets, or the RO point
`(h, r*, m*)` was programmed during a signing query. -/
theorem claim6_run (Cs L : ℕ) (pk : PK) {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)}
    (ht : Bounded Qry.isSign Qs QH t) (τ₀ : List C) (hτ : τ₀.length = QH + 1) :
    ∀ x ∈ (run (S.implTape Cs L (fun _ => S.gauss) pk (S.csG5 pk)) (withVer pk t)
        (St.init, τ₀)).support, x.2.1.ok = true →
      x.1.2 ∈ τ₀ ∨ (pk, x.1.1.2.1, x.1.1.1) ∈ x.2.1.prog := by
  intro x hsupp hok
  rw [withVer, run_bind, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨y, hy, hx⟩ := hsupp
  rw [run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨z, hz, hx⟩ := hx
  simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  have hinv := S.tapeInv_run Cs L (fun _ => S.gauss) pk (S.csG5 pk) τ₀ ht (St.init, τ₀)
    (fun _ => ⟨by rw [hτ], fun c hc => hc, by simp [St.init]⟩) y hy
  change z ∈ (hashTape y.2.1 y.2.2 (pk, y.1.2.1, y.1.1)).support at hz
  rcases hashTape_support y.2.1 y.2.2 _ z hz with
    ⟨hst, rfl⟩ | ⟨hst, hl, hz2⟩ | ⟨hst, -, hτ', -⟩ | ⟨hst, -, τ', hτ', -⟩
  · simp [hst] at hok
  · -- an existing RO entry: programmed during a signing query, or a target
    obtain ⟨-, -, h3⟩ := hinv hst
    rcases h3 _ (lookup_mem hl) with h | h
    · exact Or.inr (by rw [hz2]; exact h)
    · exact Or.inl h
  · have := (hinv hst).1; rw [hτ'] at this; simp at this
  · -- a fresh RO query: answered with the next target
    exact Or.inl ((hinv hst).2.1 _ (by rw [hτ']; exact List.mem_cons_self))

/-- If `c*` is one of the targets and the forgery verifies, `B` wins: `s₁* := c* − s₂*·h`
satisfies `s₁* + s₂*·h = ĉ_{i*}` and `‖(s₁*, s₂*)‖ ≤ β`. -/
lemma isisWin_of_mem (pk : PK) (τ₀ : List C)
    (c : C) (s₂ : T) (hc : c ∈ τ₀) (hshort : S.short (S.comp pk c s₂) = true) :
    S.IsisWin (pk, τ₀, (τ₀.idxOf c, S.comp pk c s₂)) := by
  have hlt := List.idxOf_lt_length_of_mem (α := C) (l := τ₀) hc
  exact ⟨hlt, (S.f_comp _ _ _).trans (List.getElem_idxOf (α := C) (xs := τ₀) hlt).symm, hshort⟩

omit [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
/-- In a dead-mode signing call, every RO point created by a repetition for `m` is followed by
recording `m` as signed, unless the game aborts. -/
lemma signImpl_progInv (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (st : St PK M Salt C T) (m : M)
    (hst : st.ok = true → ∀ p ∈ st.prog, p.2.2 ∈ st.sgd.map Prod.fst) :
    ∀ x ∈ (S.signImpl false Cs L pre pk cs st m).support,
      x.2.ok = true → ∀ p ∈ x.2.prog, p.2.2 ∈ x.2.sgd.map Prod.fst := by
  -- one dead-mode repetition for `m`: new points are for `m`, `sgd` unchanged
  have htr : ∀ (st' : St PK M Salt C T), ∀ y ∈ (S.trial false Cs pre pk cs m st').support,
      (∀ p ∈ y.2.prog, p ∈ st'.prog ∨ p.2.2 = m) ∧ y.2.sgd = st'.sgd := by
    intro st' y hy
    unfold trial at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    split_ifs at hy
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy; exact ⟨fun p hp => Or.inl hp, rfl⟩
    simp only [trialCore] at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    split at hr
    · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact ⟨fun p hp => Or.inl hp, rfl⟩
    · simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨cv, -, rfl⟩ := hr
      refine ⟨fun p hp => ?_, rfl⟩
      simp only [trialOut, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact Or.inr rfl
      · exact Or.inl hp
  -- an alive end of the loop has recorded `m`
  have hloop : ∀ (ℓ : ℕ) (st' : St PK M Salt C T),
      ∀ x ∈ (signLoop false (S.trial false Cs pre pk cs m) m ℓ st').support, x.2.ok = true →
        (∀ p ∈ x.2.prog, p ∈ st'.prog ∨ p.2.2 = m) ∧ m ∈ x.2.sgd.map Prod.fst ∧
          ∀ q ∈ st'.sgd, q ∈ x.2.sgd := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro st' x hx _
      simp only [signLoop, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
      refine ⟨fun p hp => Or.inl hp, by simp [St.addSig], fun q hq => List.mem_cons_of_mem _ hq⟩
    | succ ℓ ih =>
      intro st' x hx hok
      simp only [signLoop, true_and, PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      obtain ⟨hprog, hsgd⟩ := htr st' y hy
      split_ifs at hx with hd
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
        rw [hd] at hok; exact absurd hok (by simp)
      split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
        refine ⟨hprog, by simp [St.addSig], fun q hq => List.mem_cons_of_mem _ (hsgd ▸ hq)⟩
      · obtain ⟨h1, h2, h3⟩ := ih y.2 x hx hok
        refine ⟨fun p hp => ?_, h2, fun q hq => h3 q (hsgd ▸ hq)⟩
        rcases h1 p hp with h | h
        · exact hprog p h
        · exact Or.inr h
  intro x hx hok p hp
  unfold signImpl at hx
  split_ifs at hx with hd
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx
    rw [hd.2] at hok; exact absurd hok (by simp)
  have hst' : st.ok = true := by simpa using hd
  obtain ⟨h1, h2, h3⟩ := hloop L st x hx hok
  rcases h1 p hp with h | h
  · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (hst hst' p h)
    exact List.mem_map.2 ⟨q, h3 q hq, hqp⟩
  · rw [h]; exact h2

omit [Fintype C] [Nonempty C] [DecidableEq C] in
/-- In `B`'s simulation of `G₅`, every RO point programmed during a signing query for `m` is
followed by recording `m` as signed, unless the game aborts. -/
lemma implTape_progInv (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (sτ : St PK M Salt C T × List C),
      (sτ.1.ok = true → ∀ p ∈ sτ.1.prog, p.2.2 ∈ sτ.1.sgd.map Prod.fst) →
      ∀ x ∈ (S.implTape Cs L pre pk cs q sτ).support,
        x.2.1.ok = true → ∀ p ∈ x.2.1.prog, p.2.2 ∈ x.2.1.sgd.map Prod.fst := by
  intro q sτ hst x hx
  cases q with
  | sign m =>
    change x ∈ ((S.signImpl false Cs L pre pk cs sτ.1 m).map
      fun y => (y.1, (y.2, sτ.2))).support at hx
    rw [PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact S.signImpl_progInv Cs L pre pk cs sτ.1 m hst y hy
  | hash y =>
    change x ∈ (hashTape sτ.1 sτ.2 y).support at hx
    rcases hashTape_support sτ.1 sτ.2 y x hx with
      ⟨-, rfl⟩ | ⟨-, -, hx2⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, τ', -, hx2⟩
    · exact hst
    · rw [hx2]; exact hst
    · exact hst
    · rw [hx2]; exact hst

/-- **Claim 6.** `Pr[G₅ ⇒ 1] ≤ Adv^{(Q_H+1)-R-ISIS}(B)`. If `A` wins, `c*` is one of `B`'s
targets or corresponds to a signing query (`claim6_run`); in the second case `m*` was signed
(`implTape_progInv`), which the freshness condition `(m*, ·) ∉ Q` excludes. -/
theorem claim6 (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    (Thm1.game5 S A Cs L).toOuterMeasure {x | S.Win x ∧ Alive Cs x.2.2} ≤
      S.advISIS (QH + 1) (S.redB A Cs L) := by
  refine (MeasureTheory.measure_mono fun x (hx : S.Win x ∧ Alive Cs x.2.2) =>
    (⟨hx.1, hx.2.1⟩ : S.Win x ∧ x.2.2.ok = true)).trans ?_
  refine S.prob_G5_le_advISIS A Cs L Qs QH hA S.Win fun pk t ht τ₀ hτ x hx hwin hok => ?_
  obtain ⟨hshort, hfresh⟩ := hwin
  rcases S.claim6_run Cs L pk ht τ₀ hτ x hx hok with hmem | hprog
  · exact S.isisWin_of_mem pk τ₀ _ _ hmem hshort
  · -- `c*` corresponds to a signing query: `m*` was signed
    have hinv := run_support_inv _ _ (S.implTape_progInv Cs L (fun _ => S.gauss) pk (S.csG5 pk))
      (withVer pk t) (St.init, τ₀) (by simp [St.init]) x hx
    exact absurd (hinv hok _ hprog) hfresh

/-- **Claim 6 for `UF-CMA⋆` (Remark 1).** The proof of Claim 6 with "`H(h, r*, m*)` was not
programmed during a signing query" in place of the freshness condition `(m*, ·) ∉ Q`. -/
theorem claim6_star (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) :
    (Thm1.game5 S A Cs L).toOuterMeasure {x | S.WinUFstar x ∧ Alive Cs x.2.2} ≤
      S.advISIS (QH + 1) (S.redB A Cs L) := by
  refine (MeasureTheory.measure_mono fun x (hx : S.WinUFstar x ∧ Alive Cs x.2.2) =>
    (⟨hx.1, hx.2.1⟩ : S.WinUFstar x ∧ x.2.2.ok = true)).trans ?_
  refine S.prob_G5_le_advISIS A Cs L Qs QH hA S.WinUFstar fun pk t ht τ₀ hτ x hx hwin hok => ?_
  obtain ⟨hshort, hfresh⟩ := hwin
  rcases S.claim6_run Cs L pk ht τ₀ hτ x hx hok with hmem | hprog
  · exact S.isisWin_of_mem pk τ₀ _ _ hmem hshort
  · exact absurd hprog hfresh

end Scheme

end Falcon
