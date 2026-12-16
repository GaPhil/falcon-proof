import FalconProof.Falcon.Claim6

/-!
# Theorem 1: the game `G₁` and Claims 1 and 2

`G₁` (Figure 7) is the real game `G₀` with one change: it aborts once more than `C_s`
preimages have been sampled. Lean records the abort in the flag `ovr`, and a run of `G₁`
outputs 1 only if `ovr` was not raised (`Alive1`). Salt collisions are only recorded, as in
`G₀`.

* `Thm1.game1`, `Thm1.game2`: the games `G₁` and `G₂` of Theorem 1.
* `claim1`: `|Pr[G₀ ⇒ 1] - Pr[G₁ ⇒ 1]| ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ` for
  `p = p_PreSmp,β`. `G₀` and `G₁` agree until `G₁` aborts (`impl0_impl1_agree`), which gives
  `Pr[G₁ ⇒ 1] ≤ Pr[G₀ ⇒ 1]`. As in the paper, the `C_s` repetitions are
  Bernoulli trials, each succeeding with probability at least `p` given the history, so the
  number `X` of successes dominates `B(C_s, p)` (`prob_abort_succ_le`); `G₁` aborts only if
  `X ≤ Q_s`, hence with probability at most `Pr[B(C_s, p) ≤ Q_s]` (`prob_ovr1_le`).
* `claim2`: `|Pr[G₁ ⇒ 1] - Pr[G₂ ⇒ 1]| ≤ C_s(C_s + Q_H)/2^k`, where `2^k = |Salt|`. `G₁` and
  `G₂` agree until a signing salt hits an existing RO entry (`impl1_impl2_agree`), which gives
  `Pr[G₂ ⇒ 1] ≤ Pr[G₁ ⇒ 1]`; each of the
  at most `C_s` signing repetitions hits one of the at most `C_s + Q_H` entries with
  probability at most `(C_s + Q_H)/|Salt|` (`prob_coll1_le`).
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}

namespace St

/-- Alive in `G₁`: the budget was not exceeded. -/
def Alive1 (Cs : ℕ) (st : St PK M Salt C T) : Prop := st.ovr = false ∧ st.cnt ≤ Cs

lemma FlagLe.not_alive1 {Cs : ℕ} {s t : St PK M Salt C T} (h : FlagLe s t)
    (hs : ¬ Alive1 Cs s) : ¬ Alive1 Cs t := by
  rintro ⟨hovr, hcnt⟩
  apply hs
  refine ⟨?_, h.2.2.trans hcnt⟩
  by_contra hne
  have := h.1 (by simpa using hne)
  rw [hovr] at this
  exact Bool.false_ne_true this

end St

open St OC

variable [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T]

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma tsum_mul_add_const {β : Type} (P : PMF β) (f : β → ℝ≥0∞) (b : ℝ≥0∞) :
    ∑' x, P x * (f x + b) = ∑' x, P x * f x + b := by
  simp_rw [mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
/-- A bound for every key and every choice of the adversary's coins gives the bound for the
games. -/
lemma tsum_tsum_le_add {K X : Type} (G : PMF K) (A : K → PMF X) (f g : K → X → ℝ≥0∞)
    (ε : ℝ≥0∞) (h : ∀ k, G k ≠ 0 → ∀ t, A k t ≠ 0 → f k t ≤ g k t + ε) :
    ∑' k, G k * ∑' t, A k t * f k t ≤ ∑' k, G k * ∑' t, A k t * g k t + ε := by
  calc _ ≤ ∑' k, G k * ∑' t, A k t * (g k t + ε) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        by_cases hk : G k = 0
        · simp [hk]
        refine mul_le_mul_right (ENNReal.tsum_le_tsum fun t => ?_) _
        by_cases ht : A k t = 0
        · simp [ht]
        exact mul_le_mul_right (h k hk t ht) _
    _ = _ := by simp_rw [tsum_mul_add_const]

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
/-- Alive in `G₂` implies alive in `G₁`. -/
lemma St.Alive.alive1 {Cs : ℕ} {st : St PK M Salt C T} (h : Alive Cs st) : Alive1 Cs st := by
  refine ⟨?_, h.2⟩
  have h1 := h.1
  simp only [St.ok, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact h1.1

/-! ### The game `G₁` -/

/-- One repetition of `G₁`'s signing loop: abort once `C_s` preimages were sampled. -/
def trial1 (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) : PMF (Option (Salt × T) × St PK M Salt C T) :=
  if Cs ≤ st.cnt then PMF.pure (none, { st with ovr := true })
  else S.trialCore true pre pk cs m st

/-- Oracles of `G₁`. -/
def impl1 (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T) := fun q st =>
  match q with
  | .sign m => signLoop true (S.trial1 Cs pre pk cs m) m L st
  | .hash x => hashImpl true (hashLazy (C := C)) st x

namespace Thm1

/-- **The game `G₁` of Theorem 1** (`repeatmax`, Figure 7): `G₀` that aborts once more than
`C_s` preimages were sampled. It outputs 1 if the winning event holds and it did not abort
(`Alive1`). -/
def game1 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.gen.bind fun k => (A k.2).bind fun t =>
    (run (S.impl1 Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2)) (withVer k.2 t) St.init).map
      fun x => (k.2, x)

lemma game1_prob (A : Adversary PK M Salt C T) (Cs L : ℕ) (E : Outcome PK M Salt C T → Prop) :
    (game1 S A Cs L).toOuterMeasure {x | E x} =
      ∑' k, S.gen k * ∑' t, (A k.2) t *
        (run (S.impl1 Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2)) (withVer k.2 t)
          St.init).toOuterMeasure {x | E (k.2, x)} := by
  simp only [game1, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

/-- **The game `G₂` of Theorem 1** (`hashCollision`, Figure 7): `G₁` that also aborts when a
signing salt hits an existing RO entry. It outputs 1 if the winning event holds and it did not
abort (`Alive`). -/
def game2 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.game A false Cs L S.csReal hashLazy

end Thm1

/-! ### Monotonicity -/

lemma trial1_flagLe (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) : ∀ y ∈ (S.trial1 Cs pre pk cs m st).support, FlagLe st y.2 := by
  intro y hy
  unfold trial1 at hy
  split_ifs at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; exact ⟨fun _ => rfl, id, le_rfl⟩
  · exact S.trialCore_flagLe true pre pk cs m st y hy

lemma impl1_flagLe (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T) x, (S.impl1 Cs L pre pk cs q st) x ≠ 0 → FlagLe st x.2 := by
  intro q st x hx
  rw [← PMF.mem_support_iff] at hx
  cases q with
  | sign m => exact signLoop_flagLe true _ (S.trial1_flagLe Cs pre pk cs m) m L st x hx
  | hash y =>
    change x ∈ (hashImpl true hashLazy st y).support at hx
    simp only [hashImpl, Bool.true_eq_false, false_and, ↓reduceIte] at hx
    exact hashLazy_flagLe st y x hx

/-! ### Agreement of the signing loops on alive transitions -/

/-- Two signing loops agree on alive-to-alive transitions if their repetitions do and alive
states are never stopped. -/
lemma signLoop_agree_gen (g₁ g₂ : Bool) (alive : St PK M Salt C T → Prop)
    (hnot : ∀ s t, FlagLe s t → ¬ alive s → ¬ alive t)
    (hadd : ∀ s (m : M) σ, alive (s.addSig m σ) → alive s)
    (h₁ : ∀ s, alive s → ¬ (g₁ = false ∧ s.ok = false))
    (h₂ : ∀ s, alive s → ¬ (g₂ = false ∧ s.ok = false))
    (tr₁ tr₂ : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (hf₁ : ∀ st, ∀ y ∈ (tr₁ st).support, FlagLe st y.2)
    (hf₂ : ∀ st, ∀ y ∈ (tr₂ st).support, FlagLe st y.2)
    (htr : ∀ st, alive st → ∀ y, alive y.2 → tr₁ st y = tr₂ st y) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T), alive st →
      ∀ x : (Salt × T) × St PK M Salt C T, alive x.2 →
        signLoop g₁ tr₁ m ℓ st x = signLoop g₂ tr₂ m ℓ st x
  | 0, st, _, x, _ => rfl
  | ℓ + 1, st, hst, x, hx => by
    simp only [signLoop]
    -- a continuation from a dead intermediate state never ends alive
    have hdead : ∀ (g : Bool) (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T)),
        (∀ st, ∀ y ∈ (tr st).support, FlagLe st y.2) →
        ∀ y : Option (Salt × T) × St PK M Salt C T, ¬ alive y.2 →
          ∀ x : (Salt × T) × St PK M Salt C T, alive x.2 →
          (if g = false ∧ y.2.ok = false then PMF.pure (default, y.2) else
            match y.1 with
            | some σ => PMF.pure (σ, y.2.addSig m σ)
            | none => signLoop g tr m ℓ y.2) x = 0 := by
      intro g tr hf y hy x hx
      split_ifs
      · rw [PMF.pure_apply, if_neg]
        rintro rfl; exact hy hx
      · split
        · rw [PMF.pure_apply, if_neg]
          rintro rfl; exact hy (hadd _ _ _ hx)
        · rw [PMF.apply_eq_zero_iff]
          exact fun hmem => hnot _ _ (signLoop_flagLe g tr hf m ℓ y.2 x hmem) hy hx
    refine bind_agree _ _ _ _ (fun y => alive y.2) (fun x => alive x.2)
      (fun y hy => htr st hst y hy) (fun y z hy hz => ?_) (fun y z hy hz => hdead g₁ tr₁ hf₁ y hy z hz)
      (fun y z hy hz => hdead g₂ tr₂ hf₂ y hy z hz) x hx
    rw [if_neg (h₁ _ hy), if_neg (h₂ _ hy)]
    split
    · rfl
    · exact signLoop_agree_gen g₁ g₂ alive hnot hadd h₁ h₂ tr₁ tr₂ hf₁ hf₂ htr m ℓ y.2 hy z hz

/-! ### `G₀` and `G₁` agree until the budget is exceeded -/

lemma trial_trial1_agree (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) (y : Option (Salt × T) × St PK M Salt C T) (hy : Alive1 Cs y.2) :
    S.trial true Cs pre pk cs m st y = S.trial1 Cs pre pk cs m st y := by
  unfold trial trial1
  simp only [↓reduceIte]
  by_cases hC : Cs ≤ st.cnt
  · simp only [hC, ↓reduceIte]
    refine (apply_eq_zero_of_not_alive1 _ ?_ y hy).trans
      (apply_eq_zero_of_not_alive1 _ ?_ y hy).symm
    · intro z hz
      have hz' : z.2.cnt = st.cnt + 1 := by
        unfold trialCore at hz
        rw [PMF.mem_support_bind_iff] at hz
        obtain ⟨r, -, hr⟩ := hz
        split at hr
        · simp only [↓reduceIte, PMF.support_map, Set.mem_image] at hr
          obtain ⟨s, -, rfl⟩ := hr; rfl
        · simp only [PMF.support_map, Set.mem_image] at hr
          obtain ⟨cv, -, rfl⟩ := hr; rfl
      intro h; have := h.2; omega
    · intro z hz
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; simp [Alive1]
  · simp only [hC, ↓reduceIte]
where
  apply_eq_zero_of_not_alive1 {β : Type} (P : PMF (β × St PK M Salt C T))
      (h : ∀ y ∈ P.support, ¬ Alive1 Cs y.2) (x : β × St PK M Salt C T) (hx : Alive1 Cs x.2) :
      P x = 0 := by
    rw [PMF.apply_eq_zero_iff]
    exact fun hmem => h x hmem hx

/-- `G₀` and `G₁` agree on all transitions from alive states into alive states. -/
theorem impl0_impl1_agree (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T) x, Alive1 Cs st → Alive1 Cs x.2 →
      S.impl true Cs L pre pk cs hashLazy q st x = S.impl1 Cs L pre pk cs q st x := by
  intro q st x hst hx
  cases q with
  | sign m =>
    change S.signImpl true Cs L pre pk cs st m x = signLoop true (S.trial1 Cs pre pk cs m) m L st x
    simp only [signImpl, Bool.true_eq_false, false_and, ↓reduceIte]
    exact signLoop_agree_gen true true (Alive1 Cs) (fun s t h hs => h.not_alive1 hs)
      (fun s m σ h => h) (fun s _ h => by simp at h) (fun s _ h => by simp at h) _ _
      (S.trial_flagLe true Cs pre pk cs m) (S.trial1_flagLe Cs pre pk cs m)
      (fun st _ y hy => S.trial_trial1_agree Cs pre pk cs m st y hy) m L st hst x hx
  | hash y =>
    rfl

/-! ### `G₁` and `G₂` agree until a salt collision -/

lemma trial1_trial_agree (Cs : ℕ) (sk : SK) (pk : PK) (m : M) (st : St PK M Salt C T)
    (y : Option (Salt × T) × St PK M Salt C T) (hy : Alive Cs y.2) :
    S.trial1 Cs (S.preSmp sk) pk (S.csReal sk pk) m st y =
      S.trial false Cs (S.preSmp sk) pk (S.csReal sk pk) m st y := by
  unfold trial1 trial
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hC : Cs ≤ st.cnt
  · simp only [hC, ↓reduceIte]
  · simp only [hC, ↓reduceIte]
    exact S.trialCore_agree Cs sk pk m st (by omega) y hy

/-- `G₁` and `G₂` agree on all transitions from alive states into alive states. -/
theorem impl1_impl2_agree (Cs L : ℕ) (sk : SK) (pk : PK) :
    ∀ q (st : St PK M Salt C T) x, Alive Cs st → Alive Cs x.2 →
      S.impl1 Cs L (S.preSmp sk) pk (S.csReal sk pk) q st x =
        S.impl false Cs L (S.preSmp sk) pk (S.csReal sk pk) hashLazy q st x := by
  intro q st x hst hx
  cases q with
  | sign m =>
    change signLoop true (S.trial1 Cs (S.preSmp sk) pk (S.csReal sk pk) m) m L st x =
      S.signImpl false Cs L (S.preSmp sk) pk (S.csReal sk pk) st m x
    simp only [signImpl, hst.1, Bool.true_eq_false, and_false, ↓reduceIte]
    exact signLoop_agree_gen true false (Alive Cs) (fun s t h hs => h.not_alive hs)
      (fun s m σ h => h) (fun s _ h => by simp at h) (fun s hs h => by simp [hs.1] at h) _ _
      (S.trial1_flagLe Cs _ pk _ m) (S.trial_flagLe false Cs _ pk _ m)
      (fun st _ y hy => S.trial1_trial_agree Cs sk pk m st y hy) m L st hst x hx
  | hash y =>
    change hashImpl true hashLazy st y x = hashImpl false hashLazy st y x
    simp only [hashImpl, hst.1, Bool.true_eq_false, and_false, false_and, ↓reduceIte]

/-! ### Expectations in `G₁` -/

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma tsum_eq_one_of_support {β : Type} (P : PMF β) (g : β → ℝ≥0∞)
    (h : ∀ x ∈ P.support, g x = 1) : ∑' x, P x * g x = 1 := by
  calc ∑' x, P x * g x = ∑' x, P x * 1 := tsum_congr fun x => by
        by_cases hx : P x = 0
        · simp [hx]
        · rw [h x ((PMF.mem_support_iff _ _).2 hx)]
    _ = 1 := by rw [ENNReal.tsum_mul_right, P.tsum_coe, one_mul]

lemma tsum_signLoop_true_succ (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) (ℓ : ℕ) (st : St PK M Salt C T) (g : (Salt × T) × St PK M Salt C T → ℝ≥0∞) :
    ∑' x, signLoop true tr m (ℓ + 1) st x * g x =
      ∑' y, tr st y * (match y.1 with
        | some σ => g (σ, y.2.addSig m σ)
        | none => ∑' x, signLoop true tr m ℓ y.2 x * g x) := by
  simp only [signLoop, Bool.true_eq_false, false_and, ↓reduceIte, tsum_bind_mul]
  refine tsum_congr fun y => congrArg _ ?_
  rcases y.1 with _ | σ
  · rfl
  · exact tsum_pure_mul _ _

/-- One repetition of `G₁` below the budget. -/
lemma tsum_trial1_mul (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) (hC : ¬ Cs ≤ st.cnt) (g : Option (Salt × T) × St PK M Salt C T → ℝ≥0∞) :
    ∑' y, S.trial1 Cs pre pk cs m st y * g y =
      ∑' r, (PMF.uniformOfFintype Salt) r *
        (match List.lookup (pk, r, m) st.tab with
          | some c => ∑' s, pre c s * g (if S.short s then some (r, S.proj s) else none,
              { st with coll := true, cnt := st.cnt + 1 })
          | none => ∑' cv, cs cv * g (S.trialOut pk m st r cv)) := by
  simp only [trial1, hC, ↓reduceIte, trialCore, tsum_bind_mul]
  refine tsum_congr fun r => ?_
  congr 1
  rcases List.lookup (pk, r, m) st.tab with _ | c
  · simp only [tsum_map_mul]
  · simp only [↓reduceIte, tsum_map_mul]

lemma signLoop1_flag (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M) (ℓ : ℕ)
    (st : St PK M Salt C T) (P : St PK M Salt C T → Prop)
    (hP : ∀ s t, FlagLe s t → P s → P t) (hst : P st) :
    ∀ x ∈ (signLoop true (S.trial1 Cs pre pk cs m) m ℓ st).support, P x.2 := fun x hx =>
  hP _ _ (signLoop_flagLe true _ (S.trial1_flagLe Cs pre pk cs m) m ℓ st x hx) hst

/-! ### Claim 1: the successes among the `C_s` repetitions -/

/-- A repetition of `G₁`'s signing loop that also counts the successful repetitions (those
whose preimage is short). -/
def trial1S (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (x : St PK M Salt C T × ℕ) : PMF (Option (Salt × T) × (St PK M Salt C T × ℕ)) :=
  (S.trial1 Cs pre pk cs m x.1).map fun y => (y.1, (y.2, if y.1.isSome then x.2 + 1 else x.2))

/-- `G₁`'s signing loop with the success counter. -/
def loop1S (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ℕ → St PK M Salt C T × ℕ → PMF ((Salt × T) × (St PK M Salt C T × ℕ))
  | 0, x => PMF.pure (default, (x.1.addSig m default, x.2))
  | ℓ + 1, x => (S.trial1S Cs pre pk cs m x).bind fun y =>
      match y.1 with
      | some σ => PMF.pure (σ, (y.2.1.addSig m σ, y.2.2))
      | none => loop1S Cs pre pk cs m ℓ y.2

/-- The oracles of `G₁` with the success counter. -/
def impl1S (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × ℕ) := fun q x =>
  match q with
  | .sign m => S.loop1S Cs pre pk cs m L x
  | .hash h => (hashImpl true (hashLazy (C := C)) x.1 h).map fun y => (y.1, (y.2, x.2))

section Counter

variable (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))

lemma loop1S_map (m : M) : ∀ (ℓ : ℕ) (x : St PK M Salt C T × ℕ),
    (S.loop1S Cs pre pk cs m ℓ x).map (fun z => (z.1, z.2.1)) =
      signLoop true (S.trial1 Cs pre pk cs m) m ℓ x.1
  | 0, x => by simp [loop1S, signLoop, PMF.pure_map]
  | ℓ + 1, x => by
    simp only [loop1S, signLoop, trial1S, PMF.map_bind, PMF.bind_map, Bool.true_eq_false,
      false_and, ↓reduceIte]
    refine congrArg _ (funext fun y => ?_)
    rcases y with ⟨_ | σ, st⟩
    · exact loop1S_map m ℓ _
    · simp [PMF.pure_map]

/-- The success counter is bookkeeping: forgetting it gives `G₁`. -/
theorem run_impl1S_map {α : Type} (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α) :
    ∀ (st : St PK M Salt C T) (s : ℕ),
      (run (S.impl1S Cs L pre pk cs) t (st, s)).map (fun z => (z.1, z.2.1)) =
        run (S.impl1 Cs L pre pk cs) t st := by
  induction t with
  | ret a => intro st s; simp [run_ret, PMF.pure_map]
  | query q k ih =>
    intro st s
    have hq : (S.impl1S Cs L pre pk cs q (st, s)).map (fun z => (z.1, z.2.1)) =
        S.impl1 Cs L pre pk cs q st := by
      cases q with
      | sign m => exact S.loop1S_map Cs pre pk cs m L (st, s)
      | hash h =>
        change ((hashImpl true (hashLazy (C := C)) st h).map fun y => (y.1, (y.2, s))).map
          (fun z => (z.1, z.2.1)) = hashImpl true (hashLazy (C := C)) st h
        rw [PMF.map_comp]
        exact PMF.map_id _
    rw [run_query, run_query, PMF.map_bind, ← hq, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    exact ih y.1 y.2.1 y.2.2

/-- Every outcome of a signing call raises the flags and the counters only, and adds at most one
success. -/
lemma loop1S_support (m : M) : ∀ (ℓ : ℕ) (x : St PK M Salt C T × ℕ),
    ∀ z ∈ (S.loop1S Cs pre pk cs m ℓ x).support, FlagLe x.1 z.2.1 ∧ x.2 ≤ z.2.2 ∧
      z.2.2 ≤ x.2 + 1
  | 0, x, z, hz => by
    simp only [loop1S, PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨⟨id, id, le_rfl⟩, le_rfl, Nat.le_succ _⟩
  | ℓ + 1, x, z, hz => by
    simp only [loop1S, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    simp only [trial1S, PMF.support_map, Set.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    have hfl := S.trial1_flagLe Cs pre pk cs m x.1 y' hy'
    rcases hy1 : y'.1 with _ | σ <;> simp only [hy1] at hz
    · obtain ⟨h1, h2, h3⟩ := loop1S_support m ℓ _ z hz
      simp only [hy1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h1 h2 h3
      exact ⟨hfl.trans h1, h2, h3⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
      simp only [hy1, Option.isSome_some, ↓reduceIte]
      exact ⟨hfl.trans ⟨id, id, le_rfl⟩, Nat.le_succ _, le_rfl⟩

/-- At most one success per signing query: a run with at most `qs` signing queries adds at most
`qs` successes. -/
theorem run_impl1S_succ_le {α : Type} :
    ∀ {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α}, Bounded Qry.isSign qs qh t →
      ∀ (x : St PK M Salt C T × ℕ), ∀ z ∈ (run (S.impl1S Cs L pre pk cs) t x).support,
        z.2.2 ≤ x.2 + qs := by
  intro qs qh t ht
  induction ht with
  | ret qs qh a =>
    intro x z hz
    simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact Nat.le_add_right _ _
  | @queryA qs qh q k hq _ ih =>
    intro x z hz
    rw [run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    cases q with
    | hash h => simp [Qry.isSign] at hq
    | sign m =>
      have := (S.loop1S_support Cs pre pk cs m L x y hy).2.2
      have := ih y.1 y.2 z hz
      omega
  | @queryB qs qh q k hq _ ih =>
    intro x z hz
    rw [run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash h =>
      change y ∈ ((hashImpl true (hashLazy (C := C)) x.1 h).map fun y => (y.1, (y.2, x.2))).support
        at hy
      rw [PMF.support_map] at hy
      obtain ⟨y', -, rfl⟩ := hy
      exact ih y'.1 (y'.2, x.2) z hz
  | mono _ hs _ ih =>
    intro x z hz
    have := ih x z hz
    omega

/-- The potential of the binomial domination: `[s ≤ j]` once the budget is exhausted, and
`Pr[B(C_s - cnt, p) ≤ j - s]` before. -/
def psiS (p : ℝ≥0∞) (j : ℕ) (x : St PK M Salt C T × ℕ) : ℝ≥0∞ :=
  if x.1.ovr then (if x.2 ≤ j then 1 else 0) else binomCdf p (Cs - x.1.cnt) (j + 1 - x.2)

omit [Fintype Salt] [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt]
  [Inhabited C] [Inhabited T] [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] in
/-- One repetition with success probability at least `p`. -/
lemma binom_trial_le (p : ℝ≥0∞) (n j s : ℕ) :
    p * binomCdf p n (j - s) + (1 - p) * binomCdf p n (j + 1 - s) ≤
      binomCdf p (n + 1) (j + 1 - s) := by
  rcases le_or_gt s j with h | h
  · rw [show j + 1 - s = (j - s) + 1 by omega, binomCdf_succ_succ]
  · simp [show j - s = 0 by omega, show j + 1 - s = 0 by omega]

lemma loop1S_psiS {p : ℝ≥0∞} (hpre : ∀ c, p ≤ (pre c).toOuterMeasure {s | S.short s = true})
    (hcs : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (m : M) (j : ℕ) :
    ∀ (ℓ : ℕ) (x : St PK M Salt C T × ℕ),
      ∑' z, S.loop1S Cs pre pk cs m ℓ x z * psiS Cs p j z.2 ≤ psiS Cs p j x := by
  intro ℓ x
  by_cases hovr : x.1.ovr = true
  · -- the budget is exhausted: `ovr` stays raised and the counter does not decrease
    refine tsum_mul_le_of_le _ fun z hz => ?_
    obtain ⟨hfl, hs, -⟩ := S.loop1S_support Cs pre pk cs m ℓ x z ((PMF.mem_support_iff _ _).2 hz)
    simp only [psiS, hovr, hfl.1 hovr, ↓reduceIte]
    split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hovr' : x.1.ovr = false := by simpa using hovr
  induction ℓ generalizing x with
  | zero =>
    simp only [loop1S, tsum_pure_mul, psiS, St.addSig]
    exact le_rfl
  | succ ℓ ih =>
    simp only [loop1S, tsum_bind_mul]
    by_cases hC : Cs ≤ x.1.cnt
    · simp only [trial1S, trial1, hC, ↓reduceIte, PMF.pure_map, tsum_pure_mul,
        Option.isSome_none, Bool.false_eq_true]
      calc ∑' z, S.loop1S Cs pre pk cs m ℓ ({ x.1 with ovr := true }, x.2) z * psiS Cs p j z.2
          ≤ psiS Cs p j ({ x.1 with ovr := true }, x.2) := by
            refine tsum_mul_le_of_le _ fun z hz => ?_
            obtain ⟨hfl, hs, -⟩ := S.loop1S_support Cs pre pk cs m ℓ _ z
              ((PMF.mem_support_iff _ _).2 hz)
            simp only [psiS, hfl.1 rfl, ↓reduceIte]
            split_ifs <;> first | exact le_rfl | exact zero_le | omega
        _ = psiS Cs p j x := by
            simp only [psiS, hovr', Bool.false_eq_true, ↓reduceIte, Nat.sub_eq_zero_of_le hC]
            rcases le_or_gt x.2 j with h | h
            · rw [show j + 1 - x.2 = (j - x.2) + 1 by omega, binomCdf_zero_succ]; simp [h]
            · rw [show j + 1 - x.2 = 0 by omega, binomCdf_zero_right]; simp; omega
    · have hcnt : Cs - x.1.cnt = Cs - (x.1.cnt + 1) + 1 := by omega
      simp only [trial1S, tsum_map_mul]
      rw [S.tsum_trial1_mul Cs pre pk cs m x.1 hC]
      simp only [psiS, hovr', Bool.false_eq_true, ↓reduceIte, hcnt]
      refine tsum_mul_le_of_le _ fun r _ => ?_
      refine le_trans ?_ (binom_trial_le p _ j x.2)
      have hA : binomCdf p (Cs - (x.1.cnt + 1)) (j - x.2) ≤
          binomCdf p (Cs - (x.1.cnt + 1)) (j + 1 - x.2) := binomCdf_mono_right p _ (by omega)
      have hsucc : j + 1 - (x.2 + 1) = j - x.2 := by omega
      split
      · rename_i c _
        calc ∑' s, pre c s * _
            ≤ ∑' s, pre c s * (if s ∈ {s : V | S.short s = true} then
                binomCdf p (Cs - (x.1.cnt + 1)) (j - x.2) else
                binomCdf p (Cs - (x.1.cnt + 1)) (j + 1 - x.2)) :=
              ENNReal.tsum_le_tsum fun s => mul_le_mul_right (by
                by_cases hs : S.short s = true
                · simp only [hs, ↓reduceIte, Option.isSome_some, tsum_pure_mul]
                  simp [psiS, St.addSig, hovr', hsucc, hs]
                · simp only [hs, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
                    Option.isSome_none]
                  refine (ih _ (by simp [hovr']) (by simp [hovr'])).trans ?_
                  simp [psiS, hovr']) _
          _ ≤ _ := tsum_ite_le _ _ (hpre c) hA
      · calc ∑' cv, cs cv * _
            ≤ ∑' cv, cs cv * (if cv ∈ {cv : C × V | S.short cv.2 = true} then
                binomCdf p (Cs - (x.1.cnt + 1)) (j - x.2) else
                binomCdf p (Cs - (x.1.cnt + 1)) (j + 1 - x.2)) :=
              ENNReal.tsum_le_tsum fun cv => mul_le_mul_right (by
                by_cases hs : S.short cv.2 = true
                · simp only [trialOut, hs, ↓reduceIte, Option.isSome_some, tsum_pure_mul]
                  simp [psiS, St.addSig, hovr', hsucc, hs]
                · simp only [trialOut, hs, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
                    Option.isSome_none]
                  refine (ih _ (by simpa [trialOut] using hovr')
                    (by simpa [trialOut] using hovr')).trans ?_
                  simp [psiS, hovr', trialOut]) _
          _ ≤ _ := tsum_ite_le _ _ hcs hA

/-- **Binomial domination (Claim 1).** Each repetition of `G₁`'s signing loop succeeds, i.e.
samples a preimage with `‖(s₁, s₂)‖ ≤ β`, with probability at least `p` given the history.
Hence the number `X` of successes among the `C_s` repetitions dominates `B(C_s, p)`: the
probability that `G₁` uses up all `C_s` repetitions and aborts with `X ≤ j` is at most
`Pr[B(C_s, p) ≤ j] = ∑_{i=0}^{j} C(C_s,i)(1-p)^{C_s-i} pⁱ`. -/
theorem prob_abort_succ_le {p : ℝ≥0∞}
    (hpre : ∀ c, p ≤ (pre c).toOuterMeasure {s | S.short s = true})
    (hcs : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (j : ℕ) {α : Type} {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α} (ht : OC.Bounded Qry.isSign Qs QH t) :
    (run (S.impl1S Cs L pre pk cs) t (St.init, 0)).toOuterMeasure
        {x | x.2.1.ovr = true ∧ x.2.2 ≤ j} ≤ binomCdf p Cs (j + 1) := by
  have := prob_run_le Qry.isSign (S.impl1S Cs L pre pk cs)
    (fun x => x.1.ovr = true ∧ x.2 ≤ j) (fun _ _ => psiS Cs p j) (fun _ _ _ _ _ _ _ => le_rfl)
    (fun _ _ x h => by simp [psiS, h.1, h.2]) ?_ ?_ ht (St.init, 0)
  · simpa [psiS, St.init] using this
  · intro q x qs qh hq
    cases q with
    | hash h => simp [Qry.isSign] at hq
    | sign m => exact S.loop1S_psiS Cs pre pk cs hpre hcs m j L x
  · intro q x qs qh hq
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash h =>
      change ∑' y, ((hashImpl true (hashLazy (C := C)) x.1 h).map
        fun y => (y.1, (y.2, x.2))) y * psiS Cs p j y.2 ≤ _
      rw [tsum_map_mul]
      refine tsum_mul_le_of_le _ fun y hy => ?_
      obtain ⟨h1, h2, -, -⟩ := hashImpl_preserves true x.1 h y ((PMF.mem_support_iff _ _).2 hy)
      simp [psiS, h1, h2]

/-- **Claim 1, run level.** `G₁` aborts only if its `C_s` repetitions have at most `Q_s`
successes, since every signing query has at most one. Hence
`Pr[G₁ aborts] ≤ Pr[X ≤ Q_s] ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ`. -/
theorem prob_ovr1_le {p : ℝ≥0∞}
    (hpre : ∀ c, p ≤ (pre c).toOuterMeasure {s | S.short s = true})
    (hcs : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) {α : Type} {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α} (ht : OC.Bounded Qry.isSign Qs QH t) :
    (run (S.impl1 Cs L pre pk cs) t St.init).toOuterMeasure {x | x.2.ovr = true} ≤
      binomCdf p Cs (Qs + 1) := by
  rw [← S.run_impl1S_map Cs L pre pk cs t St.init 0, PMF.toOuterMeasure_map_apply]
  refine le_trans (PMF.toOuterMeasure_mono _ fun x ⟨hx, hsupp⟩ => ?_)
    (S.prob_abort_succ_le Cs L pre pk cs hpre hcs Qs ht)
  exact ⟨hx, by simpa using S.run_impl1S_succ_le Cs L pre pk cs ht (St.init, 0) x hsupp⟩

end Counter

/-! ### Claim 2: salt collisions in `G₁` -/

/-- The collision potential of `G₁`. -/
def psiColl1 (Cs : ℕ) (qs qh : ℕ) (st : St PK M Salt C T) : ℝ≥0∞ :=
  if st.coll then 1 else if qs = 0 then 0 else kColl Cs qh st

lemma psiColl1_le_kColl (Cs qs qh : ℕ) (st : St PK M Salt C T) (h : st.coll = false) :
    psiColl1 Cs qs qh st ≤ kColl Cs qh st := by
  simp only [psiColl1, h, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp

lemma signLoop1_psiColl1 (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (qs qh : ℕ) : ∀ (ℓ : ℕ) (st : St PK M Salt C T), st.coll = false →
      ∑' x, signLoop true (S.trial1 Cs pre pk cs m) m ℓ st x * psiColl1 Cs qs qh x.2 ≤
        kColl Cs qh st
  | 0, st, hst => by
    simp only [signLoop, tsum_pure_mul]
    exact psiColl1_le_kColl Cs qs qh _ hst
  | ℓ + 1, st, hst => by
    rw [tsum_signLoop_true_succ]
    by_cases hC : Cs ≤ st.cnt
    · simp only [trial1, hC, ↓reduceIte, tsum_pure_mul]
      exact signLoop1_psiColl1 Cs pre pk cs m qs qh ℓ _ hst
    · rw [S.tsum_trial1_mul Cs pre pk cs m st hC]
      have key : ∀ r : Salt,
          (match List.lookup (pk, r, m) st.tab with
            | some c => ∑' s, pre c s *
                (match (if S.short s then some (r, S.proj s) else none : Option (Salt × T)) with
                  | some σ => psiColl1 Cs qs qh
                      (({ st with coll := true, cnt := st.cnt + 1 } : St PK M Salt C T).addSig m σ)
                  | none => ∑' x, signLoop true (S.trial1 Cs pre pk cs m) m ℓ
                      { st with coll := true, cnt := st.cnt + 1 } x * psiColl1 Cs qs qh x.2)
            | none => ∑' cv, cs cv *
                (match (S.trialOut pk m st r cv).1 with
                  | some σ => psiColl1 Cs qs qh (((S.trialOut pk m st r cv).2).addSig m σ)
                  | none => ∑' x, signLoop true (S.trial1 Cs pre pk cs m) m ℓ
                      (S.trialOut pk m st r cv).2 x * psiColl1 Cs qs qh x.2)) ≤
          (if (List.lookup (pk, r, m) st.tab).isSome then 1 else
            ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
              ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
                (Fintype.card Salt : ℝ≥0∞)) := by
        intro r
        split
        · rename_i c hlook
          simp only [hlook, Option.isSome_some, ↓reduceIte]
          -- a collision: `coll` is raised and stays raised
          refine le_of_eq (tsum_eq_one_of_support _ _ fun s _ => ?_)
          split
          · simp [psiColl1, St.addSig]
          · exact tsum_eq_one_of_support _ _ fun x hx => by
              have := S.signLoop1_flag Cs pre pk cs m ℓ _ (fun st => st.coll = true)
                (fun s t h hs => h.2.1 hs) rfl x hx
              simp [psiColl1, this]
        · rename_i hlook
          simp only [hlook, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          refine tsum_mul_le_of_le _ fun cv _ => ?_
          have hc' : (S.trialOut pk m st r cv).2.coll = false := by simp [trialOut, hst]
          have hk : kColl Cs qh (S.trialOut pk m st r cv).2 =
              ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
                ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
                  (Fintype.card Salt : ℝ≥0∞) := by
            simp [kColl, trialOut]
          rw [← hk]
          split
          · exact psiColl1_le_kColl Cs qs qh _ (by simpa [St.addSig] using hc')
          · exact signLoop1_psiColl1 Cs pre pk cs m qs qh ℓ _ hc'
      calc ∑' r, (PMF.uniformOfFintype Salt) r * _
          ≤ ∑' r, (PMF.uniformOfFintype Salt) r *
              (if (List.lookup (pk, r, m) st.tab).isSome then 1 else
                ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
                  ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
                    (Fintype.card Salt : ℝ≥0∞)) :=
            ENNReal.tsum_le_tsum fun r => mul_le_mul_right (key r) _
        _ ≤ _ := tsum_salt_le Cs pk m st qh hC

/-- **Claim 2, run level.** In `G₁`, `Pr[a signing salt hits an existing RO entry] ≤
C_s (C_s + Q_H)/|Salt|`, which is `C_s (C_s + Q_H)/2^k` for the salt space `{0,1}^k`. -/
theorem prob_coll1_le (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) {α : Type}
    {Qs QH : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α}
    (ht : OC.Bounded Qry.isSign Qs QH t) :
    (run (S.impl1 Cs L pre pk cs) t St.init).toOuterMeasure {x | x.2.coll = true} ≤
      (Cs : ℝ≥0∞) * ((Cs + QH : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  have := prob_run_le Qry.isSign (S.impl1 Cs L pre pk cs) (fun st => st.coll = true)
    (psiColl1 Cs) (fun qs qh qs' qh' st hs hh => by
      unfold psiColl1
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact le_rfl
      · exact zero_le
      · omega
      · refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
        exact_mod_cast (by omega : st.tab.length + (Cs - st.cnt) + qh ≤
          st.tab.length + (Cs - st.cnt) + qh'))
    (fun qs qh st h => by simp [psiColl1, h]) ?_ ?_ ht St.init
  · refine this.trans ?_
    simp only [psiColl1, kColl, St.init, Bool.false_eq_true, ↓reduceIte, List.length_nil,
      zero_add, Nat.sub_zero]
    split_ifs <;> simp
  · intro q st qs qh hq
    cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      change ∑' x, signLoop true (S.trial1 Cs pre pk cs m) m L st x * psiColl1 Cs qs qh x.2 ≤ _
      by_cases hst : st.coll = true
      · rw [tsum_eq_one_of_support _ _ fun x hx => by
          have := S.signLoop1_flag Cs pre pk cs m L st (fun st => st.coll = true)
            (fun s t h hs => h.2.1 hs) hst x hx
          simp [psiColl1, this]]
        simp [psiColl1, hst]
      · have hst' : st.coll = false := by simpa using hst
        simp only [psiColl1, hst', Bool.false_eq_true, ↓reduceIte, Nat.add_one_ne_zero]
        exact S.signLoop1_psiColl1 Cs pre pk cs m qs qh L st hst'
  · intro q st qs qh hq
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x =>
      change ∑' y, hashImpl true hashLazy st x y * psiColl1 Cs qs qh y.2 ≤ _
      refine tsum_mul_le_of_le _ fun y hy => ?_
      obtain ⟨h1, -, h3, h4⟩ := hashImpl_preserves true st x y ((PMF.mem_support_iff _ _).2 hy)
      unfold psiColl1 kColl
      rw [h1, h3]
      split_ifs <;> try simp
      refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
      exact_mod_cast (by omega)

/-! ### `G₁` never exceeds the budget, and the verification query raises no flag -/

lemma impl1_cnt_le (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    ∀ q (st : St PK M Salt C T), st.cnt ≤ Cs →
      ∀ x ∈ (S.impl1 Cs L pre pk cs q st).support, x.2.cnt ≤ Cs := by
  have htr : ∀ (m : M) (st : St PK M Salt C T), st.cnt ≤ Cs →
      ∀ y ∈ (S.trial1 Cs pre pk cs m st).support, y.2.cnt ≤ Cs := by
    intro m st hst y hy
    unfold trial1 at hy
    split_ifs at hy with hC
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hst
    · unfold trialCore at hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨r, -, hr⟩ := hy
      split at hr
      · simp only [↓reduceIte, PMF.support_map, Set.mem_image] at hr
        obtain ⟨s, -, rfl⟩ := hr
        simp only; omega
      · simp only [PMF.support_map, Set.mem_image] at hr
        obtain ⟨cv, -, rfl⟩ := hr
        simp only [trialOut]; omega
  have hloop : ∀ (m : M) (ℓ : ℕ) (st : St PK M Salt C T), st.cnt ≤ Cs →
      ∀ x ∈ (signLoop true (S.trial1 Cs pre pk cs m) m ℓ st).support, x.2.cnt ≤ Cs := by
    intro m ℓ
    induction ℓ with
    | zero =>
      intro st hst x hx
      simp only [signLoop, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hst
    | succ ℓ ih =>
      intro st hst x hx
      simp only [signLoop, Bool.true_eq_false, false_and, ↓reduceIte,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      have hy' := htr m st hst y hy
      split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy'
      · exact ih y.2 hy' x hx
  intro q st hst x hx
  cases q with
  | sign m => exact hloop m L st hst x hx
  | hash y =>
    obtain ⟨h1, -⟩ := hashImpl_preserves true st y x hx
    rw [h1]; exact hst

lemma prob_cnt1_gt_eq_zero (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    {α : Type} (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α) :
    (run (S.impl1 Cs L pre pk cs) t St.init).toOuterMeasure {x | Cs < x.2.cnt} = 0 := by
  have hinv := run_support_inv _ (fun st : St PK M Salt C T => st.cnt ≤ Cs)
    (S.impl1_cnt_le Cs L pre pk cs) t St.init (by simp [St.init])
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro x hx hx'
  have := hinv x hx
  simp only [Set.mem_ofPred_eq] at hx'
  omega

/-- A flag that hash calls do not change is the same before and after the verification
query. -/
lemma prob_withVer_flag (I : Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T))
    (F : St PK M Salt C T → Bool)
    (hI : ∀ st x, ∀ z ∈ (I (Qry.hash x) st).support, F z.2 = F st) (pk : PK)
    (t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)) :
    (run I (withVer pk t) St.init).toOuterMeasure {x | F x.2 = true} =
    (run I t St.init).toOuterMeasure {x | F x.2 = true} := by
  rw [withVer, run_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun y => ?_
  rw [run_query, PMF.toOuterMeasure_bind_apply]
  have hc : ∑' z, I (Qry.hash (pk, y.1.2.1, y.1.1)) y.2 z *
      (run I (OC.ret (Prod.mk (β := C) y.1 z.1)) z.2).toOuterMeasure {x | F x.2 = true} =
      if F y.2 = true then 1 else 0 := by
    calc _ = ∑' z, I (Qry.hash (pk, y.1.2.1, y.1.1)) y.2 z *
          (if F y.2 = true then (1 : ℝ≥0∞) else 0) := by
          refine tsum_congr fun z => ?_
          by_cases hz : I (Qry.hash (pk, y.1.2.1, y.1.1)) y.2 z = 0
          · rw [hz, zero_mul, zero_mul]
          · rw [run_ret, PMF.toOuterMeasure_pure_apply]
            have := hI _ _ z ((PMF.mem_support_iff _ _).2 hz)
            simp only [Set.mem_ofPred_eq, this]
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hc, Set.indicator]
  split_ifs <;> simp_all

/-! ### Claims 1 and 2 -/

/-- **Claim 1.** `|Pr[G₀ ⇒ 1] - Pr[G₁ ⇒ 1]| ≤ ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ` for
`p = p_PreSmp,β`, for every event `E` of the final outcome (`G₁ ⇒ 1` means `E` and no abort). -/
theorem claim1 (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (E : Outcome PK M Salt C T → Prop) :
    absDiff ((S.ufcma A L).toOuterMeasure {x | E x})
        ((Thm1.game1 S A Cs L).toOuterMeasure {x | E x ∧ Alive1 Cs x.2.2}) ≤
      binomCdf S.pPreSmp Cs (Qs + 1) := by
  rw [absDiff_le_iff, ufcma_eq_game S A L Cs, game_prob, Thm1.game1_prob]
  have hI : ∀ k : SK × PK, DeadStable (S.impl true Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2)
      hashLazy) (Alive1 Cs) := fun k q st x hst hx =>
    (S.impl_flagLe true Cs L _ k.2 _ q st x hx).not_alive1 hst
  have hJ : ∀ k : SK × PK, DeadStable (S.impl1 Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2))
      (Alive1 Cs) := fun k q st x hst hx =>
    (S.impl1_flagLe Cs L _ k.2 _ q st x hx).not_alive1 hst
  constructor
  all_goals refine tsum_tsum_le_add _ _ _ _ _ fun k hk t ht => ?_
  · set R := run (S.impl1 Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2)) (withVer k.2 t) St.init
    refine (prob_run_le_add_dead (hI k) (hJ k) (S.impl0_impl1_agree Cs L _ k.2 _)
      (fun x => E (k.2, x)) _ _).trans (add_le_add_right ?_ _)
    -- the abort event: the budget was exceeded
    calc R.toOuterMeasure {x | ¬ Alive1 Cs x.2}
        ≤ R.toOuterMeasure ({x | x.2.ovr = true} ∪ {x | Cs < x.2.cnt}) :=
          MeasureTheory.measure_mono fun x hx => by
            simp only [Alive1, not_and, not_le] at hx
            by_cases h : x.2.ovr = true
            · exact Or.inl h
            · exact Or.inr (hx (by simpa using h))
      _ ≤ R.toOuterMeasure {x | x.2.ovr = true} + R.toOuterMeasure {x | Cs < x.2.cnt} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ binomCdf S.pPreSmp Cs (Qs + 1) + 0 := by
          gcongr
          · exact S.prob_ovr1_le Cs L _ k.2 _ (S.pPreSmp_le k hk)
              (S.csReal_short_ge k.1 k.2 (S.pPreSmp_le k hk)) (bounded_withVer k.2 (hA k.2 t ht))
          · exact (S.prob_cnt1_gt_eq_zero Cs L _ k.2 _ _).le
      _ = _ := add_zero _
  · -- `G₀` and `G₁` agree until `G₁` aborts
    refine ((prob_alive_eq (hI k) (hJ k) (S.impl0_impl1_agree Cs L _ k.2 _) (fun x => E (k.2, x))
      (withVer k.2 t) St.init).symm.trans_le ?_)
    exact le_add_right (MeasureTheory.measure_mono fun x (hx : E (k.2, x) ∧ Alive1 Cs x.2) => hx.1)

/-- **Claim 2.** `|Pr[G₁ ⇒ 1] - Pr[G₂ ⇒ 1]| ≤ C_s(C_s + Q_H)/2^k`, for every event `E` of the
final outcome, with `2^k = |Salt|` for the salt space `{0,1}^k`. -/
theorem claim2 (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ)
    (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (E : Outcome PK M Salt C T → Prop) :
    absDiff ((Thm1.game1 S A Cs L).toOuterMeasure {x | E x ∧ Alive1 Cs x.2.2})
        ((Thm1.game2 S A Cs L).toOuterMeasure {x | E x ∧ Alive Cs x.2.2}) ≤
      (Cs : ℝ≥0∞) * ((Cs + QH : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  rw [absDiff_le_iff, Thm1.game1_prob, Thm1.game2, game_prob]
  have heq : ∀ (k : SK × PK) t, _ := fun (k : SK × PK) t => prob_alive_eq (fun q st x hst hx =>
      (S.impl1_flagLe Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2) q st x hx).not_alive hst)
    (S.impl_deadStable false Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2) Cs)
    (S.impl1_impl2_agree Cs L k.1 k.2) (fun x => E (k.2, x)) (withVer k.2 t) St.init
  constructor
  all_goals refine tsum_tsum_le_add _ _ _ _ _ fun k _ t ht => ?_
  · set R := run (S.impl1 Cs L (S.preSmp k.1) k.2 (S.csReal k.1 k.2)) (withVer k.2 t) St.init
    calc R.toOuterMeasure {x | E (k.2, x) ∧ Alive1 Cs x.2}
        ≤ R.toOuterMeasure ({x | E (k.2, x) ∧ Alive Cs x.2} ∪ {x | x.2.coll = true}) :=
          MeasureTheory.measure_mono fun x hx => by
            by_cases h : x.2.coll = true
            · exact Or.inr h
            · refine Or.inl ⟨hx.1, ?_, hx.2.2⟩
              simp [St.ok, hx.2.1, (by simpa using h : x.2.coll = false)]
      _ ≤ R.toOuterMeasure {x | E (k.2, x) ∧ Alive Cs x.2} +
            R.toOuterMeasure {x | x.2.coll = true} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ _ := by
          rw [heq k t, prob_withVer_flag _ (fun st => st.coll) (fun st x z hz =>
            (hashImpl_preserves true st x z hz).2.2.1) k.2 t]
          exact add_le_add_right (S.prob_coll1_le Cs L _ k.2 _ (hA k.2 t ht)) _
  · -- `G₁` and `G₂` agree until `G₂` aborts on a salt collision
    refine (heq k t).symm.trans_le ?_
    exact le_add_right (MeasureTheory.measure_mono fun x (hx : E (k.2, x) ∧ Alive Cs x.2) =>
      (⟨hx.1, St.Alive.alive1 hx.2⟩ : E (k.2, x) ∧ Alive1 Cs x.2))

end Scheme

end Falcon
