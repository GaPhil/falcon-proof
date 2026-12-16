import FalconProof.Falcon.Scheme

/-!
# Flags, alive states and monotonicity

A state is *alive* (for budget `C_s`) if no flag is raised and at most `C_s` preimages have
been sampled. Flags and the counter only increase (`FlagLe`), so dead states stay dead
(`impl_deadStable`). `trialCore_agree`: a real and a dead-mode repetition agree on alive
outcomes.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}

namespace St

/-- Flags and the preimage counter only ever go up. -/
def FlagLe (s t : St PK M Salt C T) : Prop :=
  (s.ovr = true → t.ovr = true) ∧ (s.coll = true → t.coll = true) ∧ s.cnt ≤ t.cnt

lemma FlagLe.refl (s : St PK M Salt C T) : FlagLe s s := ⟨id, id, le_rfl⟩

lemma FlagLe.trans {s t u : St PK M Salt C T} (h₁ : FlagLe s t) (h₂ : FlagLe t u) :
    FlagLe s u := ⟨fun h => h₂.1 (h₁.1 h), fun h => h₂.2.1 (h₁.2.1 h), h₁.2.2.trans h₂.2.2⟩

lemma FlagLe.ok_false {s t : St PK M Salt C T} (h : FlagLe s t) (hs : s.ok = false) :
    t.ok = false := by
  simp only [ok, Bool.and_eq_false_iff, Bool.not_eq_false'] at hs ⊢
  rcases hs with h' | h'
  · exact Or.inl (h.1 h')
  · exact Or.inr (h.2.1 h')

/-- Alive for budget `C_s`: no flag raised and at most `C_s` preimages sampled. -/
def Alive (Cs : ℕ) (st : St PK M Salt C T) : Prop := st.ok = true ∧ st.cnt ≤ Cs

lemma FlagLe.not_alive {Cs : ℕ} {s t : St PK M Salt C T} (h : FlagLe s t) (hs : ¬ Alive Cs s) :
    ¬ Alive Cs t := by
  rintro ⟨hok, hcnt⟩
  apply hs
  refine ⟨?_, h.2.2.trans hcnt⟩
  by_contra hne
  have h1 : s.ok = false := by simpa using hne
  rw [h.ok_false h1] at hok
  exact Bool.false_ne_true hok

end St

open St

variable [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T]

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### Monotonicity -/

omit [Fintype Salt] [Nonempty Salt] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma hashLazy_flagLe (st : St PK M Salt C T) (x : PK × Salt × M) :
    ∀ y ∈ (hashLazy st x).support, FlagLe st y.2 := by
  intro y hy
  unfold hashLazy at hy
  split at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact FlagLe.refl _
  · simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨c, -, rfl⟩ := hy
    exact ⟨id, id, le_rfl⟩

lemma trialCore_flagLe (ghost : Bool) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) :
    ∀ y ∈ (S.trialCore ghost pre pk cs m st).support, FlagLe st y.2 := by
  intro y hy
  unfold trialCore at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨r, -, hr⟩ := hy
  split at hr
  · split_ifs at hr
    · simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨s, -, rfl⟩ := hr
      exact ⟨id, fun _ => rfl, Nat.le_succ _⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr; exact ⟨id, fun _ => rfl, le_rfl⟩
  · simp only [PMF.support_map, Set.mem_image] at hr
    obtain ⟨cv, -, rfl⟩ := hr
    exact ⟨id, id, Nat.le_succ _⟩

lemma trial_flagLe (ghost : Bool) (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) : ∀ y ∈ (S.trial ghost Cs pre pk cs m st).support, FlagLe st y.2 := by
  intro y hy
  unfold trial at hy
  split_ifs at hy
  · exact S.trialCore_flagLe true pre pk cs m st y hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨fun _ => rfl, id, le_rfl⟩
  · exact S.trialCore_flagLe false pre pk cs m st y hy

lemma signLoop_flagLe (ghost : Bool)
    (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (htr : ∀ st, ∀ y ∈ (tr st).support, FlagLe st y.2) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), ∀ x ∈ (signLoop ghost tr m ℓ st).support, FlagLe st x.2
  | 0, st, x, hx => by
    simp only [signLoop, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact FlagLe.refl _
  | ℓ + 1, st, x, hx => by
    simp only [signLoop, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    refine FlagLe.trans (htr st y hy) ?_
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact FlagLe.refl _
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx; exact FlagLe.refl _
      · exact signLoop_flagLe ghost tr htr m ℓ y.2 x hx

lemma impl_flagLe (ghost : Bool) (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T) x, (S.impl ghost Cs L pre pk cs hashLazy q st) x ≠ 0 →
      FlagLe st x.2 := by
  intro q st x hx
  rw [← PMF.mem_support_iff] at hx
  cases q with
  | sign m =>
    change x ∈ (S.signImpl ghost Cs L pre pk cs st m).support at hx
    unfold signImpl at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact FlagLe.refl _
    · exact signLoop_flagLe ghost _ (S.trial_flagLe ghost Cs pre pk cs m) m L st x hx
  | hash y =>
    change x ∈ (hashImpl ghost hashLazy st y).support at hx
    unfold hashImpl at hx
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact FlagLe.refl _
    · exact hashLazy_flagLe st y x hx

/-- Dead states stay dead, in every game. -/
theorem impl_deadStable (ghost : Bool) (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (Cs' : ℕ) : DeadStable (S.impl ghost Cs L pre pk cs hashLazy) (Alive Cs') :=
  fun q st x hst hx => (S.impl_flagLe ghost Cs L pre pk cs q st x hx).not_alive hst

/-! ### Agreement of repetitions on alive transitions -/

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma apply_eq_zero_of_not_alive {β : Type} {Cs : ℕ} (P : PMF (β × St PK M Salt C T))
    (h : ∀ y ∈ P.support, ¬ Alive Cs y.2) (x : β × St PK M Salt C T) (hx : Alive Cs x.2) :
    P x = 0 := by
  rw [PMF.apply_eq_zero_iff]
  exact fun hmem => h x hmem hx

lemma trialCore_agree (Cs : ℕ) (sk : SK) (pk : PK) (m : M) (st : St PK M Salt C T)
    (hC : st.cnt < Cs) (y : Option (Salt × T) × St PK M Salt C T) (hy : Alive Cs y.2) :
    S.trialCore true (S.preSmp sk) pk (S.csReal sk pk) m st y =
      S.trialCore false (S.preSmp sk) pk (S.csReal sk pk) m st y := by
  unfold trialCore
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun r => ?_
  congr 1
  split
  · refine (apply_eq_zero_of_not_alive _ ?_ y hy).trans (apply_eq_zero_of_not_alive _ ?_ y hy).symm
    · intro z hz
      simp only [↓reduceIte, PMF.support_map, Set.mem_image] at hz
      obtain ⟨s, -, rfl⟩ := hz
      simp [Alive, ok]
    · intro z hz
      simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [Alive, ok]
  · rfl

end Scheme

end Falcon
