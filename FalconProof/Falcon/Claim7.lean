import FalconProof.Falcon.Claim11

/-!
# Claim 7 of Theorem 2 (the hop `G₁ → G₂`)

The paper states that Claim 7 is implicit in [BBD+23, Thm. 3] and gives no further proof.
`claim7_proof` proves it for the Lean games `Thm2.game1` (the real game: every repetition writes
its point into the RO table) and `Thm2.game2` (only the accepted repetition programs the RO, and
the game aborts if that point is already in the table), with no hypothesis beyond those of the
games.

The proof runs `G₂` with a log (`implW`). The log holds, in order, every point that `G₁` writes
into its RO table, with its value and its kind (`Knd`): a fresh hash query, an accepted
repetition or a rejected one. The bad event is that two log entries have the same RO point.

* **Coupling** (`run_dom`, `stepE_dom`). `stF` rebuilds the state of `G₁` from the log. From a
  state whose logged points are distinct, every transition of the logged `G₂` into such a state
  is a transition of `G₁` with the same probability. Hence `Pr[G₁ ⇒ 1]` and `Pr[G₂ ⇒ 1]` differ
  by at most the probability of the bad event.
* **Deferred salts** (`run_fill`, `run_implW_fill`). The salt of a rejected repetition is used
  only in the log. The lazy log (`mkL`) stores no salt for it, and `fillL` samples these salts
  after the run. The logged `G₂` with the salts sampled during the run is the lazy one followed
  by `fillL`.
* **Potential** (`run_exp_le`, `PsiW`, `lazy_bound`). In the lazy game, the salt of a repetition
  equals the salt of a given earlier entry with probability at most `1/|Salt|`, and a fresh hash
  point equals the point of a given rejected entry with probability at most `1/|Salt|`. Each
  repetition is accepted with probability at least `p`, so the expected number of such pairs
  is at most `Q_s (Q_s + 1)/(2p²) + Q_H Q_s/p` (`final_arith`), which is at most the paper's
  `((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s`.
-/

open scoped ENNReal NNReal

noncomputable section

namespace Falcon

/-! ### Generic lemmas on runs -/

section Generic

open OC

variable {Q : Type} {R : Q → Type} {σ τ α : Type}

/-- **Domination until bad.** Let `F` map states of `J` to states of `I`. If, from every good
state satisfying the invariant `P`, the transitions of `J` into good states are dominated by
those of `I` (after `F`), then the same holds for runs. Bad states stay bad. -/
theorem run_dom (I : Impl Q R σ) (J : Impl Q R τ) (F : τ → σ) (G P : τ → Prop)
    [DecidablePred G]
    (hG : ∀ q t x, ¬ G t → J q t x ≠ 0 → ¬ G x.2)
    (hP : ∀ q t x, P t → J q t x ≠ 0 → P x.2)
    (hstep : ∀ q t, G t → P t → ∀ g : R q × σ → ℝ≥0∞,
      ∑' x, J q t x * (if G x.2 then g (x.1, F x.2) else 0) ≤ ∑' y, I q (F t) y * g y) :
    ∀ (tr : OC Q R α) (t : τ), P t → ∀ g : α × σ → ℝ≥0∞,
      ∑' x, run J tr t x * (if G x.2 then g (x.1, F x.2) else 0) ≤
        ∑' y, run I tr (F t) y * g y := by
  have hdead : ∀ (tr : OC Q R α) (t : τ), ¬ G t → ∀ g : α × σ → ℝ≥0∞,
      ∑' x, run J tr t x * (if G x.2 then g (x.1, F x.2) else 0) = 0 := by
    intro tr t ht g
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : run J tr t x = 0
    · simp [hx]
    · have := run_support_inv J (fun s => ¬ G s)
        (fun q st h x hx => hG q st x h ((PMF.mem_support_iff _ _).1 hx)) tr t ht x
        ((PMF.mem_support_iff _ _).2 hx)
      simp [this]
  intro tr
  induction tr with
  | ret a =>
    intro t _ g
    rw [run_ret, run_ret, tsum_pure_mul, tsum_pure_mul]
    split_ifs <;> simp
  | query q k ih =>
    intro t hPt g
    by_cases hGt : G t
    · rw [run_query, run_query, tsum_bind_mul, tsum_bind_mul]
      calc ∑' x, J q t x * ∑' z, run J (k x.1) x.2 z * (if G z.2 then g (z.1, F z.2) else 0)
          ≤ ∑' x, J q t x * (if G x.2 then
              (fun y : R q × σ => ∑' z, run I (k y.1) y.2 z * g z) (x.1, F x.2) else 0) := by
            refine ENNReal.tsum_le_tsum fun x => ?_
            by_cases hx : J q t x = 0
            · simp [hx]
            refine mul_le_mul_right ?_ _
            split_ifs with hGx
            · exact ih x.1 x.2 (hP q t x hPt hx) g
            · exact (hdead (k x.1) x.2 hGx g).le
        _ ≤ _ := hstep q t hGt hPt (fun y : R q × σ => ∑' z, run I (k y.1) y.2 z * g z)
    · rw [hdead _ t hGt g]
      exact zero_le

/-- **Expected potential.** A budget-indexed potential `Ψ` that bounds the value `V` and that
no oracle call increases on average (from states satisfying the invariant `P`) bounds the
expected value of `V` at the end of every bounded run. -/
theorem run_exp_le (isA : Q → Bool) (J : Impl Q R σ) (P : σ → Prop) (V : σ → ℝ≥0∞)
    (Ψ : ℕ → ℕ → σ → ℝ≥0∞)
    (hP : ∀ q st x, P st → J q st x ≠ 0 → P x.2)
    (hmono : ∀ qs qh qs' qh' st, qs ≤ qs' → qh ≤ qh' → Ψ qs qh st ≤ Ψ qs' qh' st)
    (hleaf : ∀ qs qh st, P st → V st ≤ Ψ qs qh st)
    (hA : ∀ q st qs qh, P st → isA q = true →
      ∑' x, J q st x * Ψ qs qh x.2 ≤ Ψ (qs + 1) qh st)
    (hB : ∀ q st qs qh, P st → isA q = false →
      ∑' x, J q st x * Ψ qs qh x.2 ≤ Ψ qs (qh + 1) st) :
    ∀ {qs qh : ℕ} {t : OC Q R α}, Bounded isA qs qh t →
      ∀ st, P st → ∑' x, run J t st x * V x.2 ≤ Ψ qs qh st := by
  intro qs qh t hb
  induction hb with
  | ret qs qh a =>
    intro st hst
    rw [run_ret, tsum_pure_mul]
    exact hleaf qs qh st hst
  | @queryA qs qh q k hq _ ih =>
    intro st hst
    rw [run_query, tsum_bind_mul]
    calc ∑' x, J q st x * ∑' y, run J (k x.1) x.2 y * V y.2
        ≤ ∑' x, J q st x * Ψ qs qh x.2 := ENNReal.tsum_le_tsum fun x => by
          by_cases hx : J q st x = 0
          · simp [hx]
          · exact mul_le_mul_right (ih x.1 x.2 (hP q st x hst hx)) _
      _ ≤ _ := hA q st qs qh hst hq
  | @queryB qs qh q k hq _ ih =>
    intro st hst
    rw [run_query, tsum_bind_mul]
    calc ∑' x, J q st x * ∑' y, run J (k x.1) x.2 y * V y.2
        ≤ ∑' x, J q st x * Ψ qs qh x.2 := ENNReal.tsum_le_tsum fun x => by
          by_cases hx : J q st x = 0
          · simp [hx]
          · exact mul_le_mul_right (ih x.1 x.2 (hP q st x hst hx)) _
      _ ≤ _ := hB q st qs qh hst hq
  | mono _ hs hh ih =>
    intro st hst
    exact (ih st hst).trans (hmono _ _ _ _ st hs hh)

/-- **Deferred sampling.** If sampling `fill` and then a call of `I` is the same as a call of
`J` followed by `fill`, the same holds for runs. -/
theorem run_fill (I : Impl Q R σ) (J : Impl Q R τ) (fill : τ → PMF σ)
    (h : ∀ q t, (fill t).bind (I q) = (J q t).bind fun x => (fill x.2).map fun s => (x.1, s)) :
    ∀ (tr : OC Q R α) (t : τ), (fill t).bind (run I tr) =
      (run J tr t).bind fun x => (fill x.2).map fun s => (x.1, s)
  | .ret a, t => by
    simp only [run_ret, PMF.pure_bind]
    rw [← PMF.bind_pure_comp]; rfl
  | .query q k, t => by
    simp only [run_query]
    calc (fill t).bind (fun s => (I q s).bind fun x => run I (k x.1) x.2)
        = ((fill t).bind (I q)).bind fun x => run I (k x.1) x.2 := by rw [PMF.bind_bind]
      _ = ((J q t).bind fun x => (fill x.2).map fun s => (x.1, s)).bind
            fun x => run I (k x.1) x.2 := by rw [h]
      _ = (J q t).bind fun x => (fill x.2).bind (run I (k x.1)) := by
            rw [PMF.bind_bind]; congr 1; funext x
            rw [PMF.bind_map]; rfl
      _ = (J q t).bind fun x => (run J (k x.1) x.2).bind
            fun y => (fill y.2).map fun s => (y.1, s) := by
            congr 1; funext x; exact run_fill I J fill h (k x.1) x.2
      _ = _ := by rw [PMF.bind_bind]

end Generic

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

namespace C7

/-- The kind of a log entry: a fresh hash query, an accepted or a rejected repetition. -/
inductive Knd
  | hash
  | acc
  | rej
  deriving DecidableEq

/-- A log entry: kind, RO point `(pk, r, m)` and value `c`. -/
abbrev Ent (PK M Salt C : Type) := Knd × (PK × Salt × M) × C

/-- The RO point of an entry. -/
abbrev pt (e : Ent PK M Salt C) : PK × Salt × M := e.2.1

/-- The table entry of a log entry in `G₂`: rejected repetitions program nothing. -/
def fx (e : Ent PK M Salt C) : Option ((PK × Salt × M) × C) :=
  if e.1 = Knd.rej then none else some (e.2.1, e.2.2)

/-- The programmed point of a log entry in `G₂`. -/
def fp (e : Ent PK M Salt C) : Option (PK × Salt × M) :=
  if e.1 = Knd.acc then some e.2.1 else none

/-- The point of a log entry that `G₁` records in `prog`: every repetition. -/
def fq (e : Ent PK M Salt C) : Option (PK × Salt × M) :=
  if e.1 = Knd.hash then none else some e.2.1

/-- The log entry of a repetition, salts sampled during the run (`b`: accepted). -/
def mkE (b : Bool) (x : PK × Salt × M) (c : C) : Ent PK M Salt C :=
  (if b then Knd.acc else Knd.rej, x, c)

/-- The log entry of a repetition in the lazy log: a rejected repetition stores no salt. -/
def mkL (b : Bool) (x : PK × Salt × M) (c : C) : Ent PK M Salt C :=
  if b then (Knd.acc, x, c) else (Knd.rej, (x.1, default, x.2.2), c)

/-- Sample the salt of a rejected entry. -/
def fillE (e : Ent PK M Salt C) : PMF (Ent PK M Salt C) :=
  if e.1 = Knd.rej then
    (PMF.uniformOfFintype Salt).map fun r => (Knd.rej, (e.2.1.1, r, e.2.1.2.2), e.2.2)
  else PMF.pure e

/-- Sample the salts of all rejected entries of a log, independently. -/
def fillL : List (Ent PK M Salt C) → PMF (List (Ent PK M Salt C))
  | [] => PMF.pure []
  | e :: w => (fillE e).bind fun x => (fillL w).map (x :: ·)

/-- A hash query of `G₂` with its log entry. -/
def hashW (st : St PK M Salt C T) (x : PK × Salt × M) :
    PMF (C × St PK M Salt C T × List (Ent PK M Salt C)) :=
  if st.ok = false then PMF.pure (default, st, [])
  else match List.lookup x st.tab with
    | some c => PMF.pure (c, st, [])
    | none => (PMF.uniformOfFintype C).map fun c =>
        (c, { st with tab := (x, c) :: st.tab, nh := st.nh + 1 }, [(Knd.hash, x, c)])

end C7

open C7

variable (S : Scheme SK PK M Salt C V T)

/-- A repetition of `G₂` with its log entry. -/
def trialW (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (pk : PK) (cs : PMF (C × V))
    (m : M) (st : St PK M Salt C T) :
    PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)) :=
  (PMF.uniformOfFintype Salt).bind fun r => cs.map fun cv =>
    ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2, [mk (S.short cv.2) (pk, r, m) cv.1])

/-- The repeat loop of `G₂` with at most `ℓ` repetitions; it returns the new log entries. -/
def loopW (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))) (m : M) :
    ℕ → St PK M Salt C T → PMF ((Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))
  | 0, st => PMF.pure (default, st.addSig m default, [])
  | ℓ + 1, st => (tr st).bind fun y =>
      if y.2.1.ok = false then PMF.pure (default, y.2.1, y.2.2)
      else match y.1 with
        | some σ => PMF.pure (σ, y.2.1.addSig m σ, y.2.2)
        | none => (loopW tr m ℓ y.2.1).map fun z => (z.1, z.2.1, z.2.2 ++ y.2.2)

/-- The rest of the loop after a repetition with outcome `y`. -/
def contW (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))) (m : M) (ℓ : ℕ)
    (y : Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)) :
    PMF ((Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)) :=
  if y.2.1.ok = false then PMF.pure (default, y.2.1, y.2.2)
  else match y.1 with
    | some σ => PMF.pure (σ, y.2.1.addSig m σ, y.2.2)
    | none => (loopW tr m ℓ y.2.1).map fun z => (z.1, z.2.1, z.2.2 ++ y.2.2)

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited C] in
lemma loopW_succ (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))) (m : M) (ℓ : ℕ)
    (st : St PK M Salt C T) : loopW tr m (ℓ + 1) st = (tr st).bind (contW tr m ℓ) := rfl

/-- The signing oracle of `G₂` with its new log entries. -/
def signW (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (L : ℕ) (pk : PK)
    (cs : PMF (C × V)) (st : St PK M Salt C T) (m : M) :
    PMF ((Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)) :=
  if st.ok = false then PMF.pure (default, st, []) else loopW (S.trialW mk pk cs m) m L st

/-- An oracle call of `G₂` with its new log entries. -/
def stepW (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (L : ℕ) (pk : PK)
    (cs : PMF (C × V)) (q : Qry PK M Salt) (st : St PK M Salt C T) :
    PMF (Ans PK M Salt C T q × St PK M Salt C T × List (Ent PK M Salt C)) :=
  match q with
  | .sign m => S.signW mk L pk cs st m
  | .hash x => hashW (C := C) st x

/-- **`G₂` with a log.** The oracles of `G₂`; each call prepends its new entries to the log. -/
def implW (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (L : ℕ) (pk : PK)
    (cs : PMF (C × V)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List (Ent PK M Salt C)) :=
  fun q sl => (S.stepW mk L pk cs q sl.1).map fun y => (y.1, (y.2.1, y.2.2 ++ sl.2))

/-! ### The logged game is `G₂` -/

lemma trialW_proj (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (pk : PK)
    (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T) :
    (S.trialW mk pk cs m st).map (fun y => (y.1, y.2.1)) = S.trialP false 0 pk cs m st := by
  simp only [trialW, trialP, trialPCore, PMF.map_bind, PMF.map_comp]
  simp
  rfl

lemma loopW_proj (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)))
    (tr' : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T)) (m : M)
    (h : ∀ st, (tr st).map (fun y => (y.1, y.2.1)) = tr' st) :
    ∀ ℓ st, (loopW tr m ℓ st).map (fun y => (y.1, y.2.1)) = loopP false tr' m ℓ st
  | 0, st => by simp [loopW, loopP, PMF.pure_map]
  | ℓ + 1, st => by
    rw [loopW_succ, loopP_succ, PMF.map_bind, ← h st, PMF.bind_map]
    congr 1; funext y
    rcases y with ⟨o, s, w⟩
    simp only [Function.comp, contW, contP]
    split_ifs with hy
    · simp [PMF.pure_map]
    · cases o with
      | none =>
        simp only [PMF.map_comp]
        exact loopW_proj tr tr' m h ℓ s
      | some σ => simp [PMF.pure_map]

lemma implW_proj (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) (L : ℕ) (pk : PK)
    (cs : PMF (C × V)) (q : Qry PK M Salt) (sl : St PK M Salt C T × List (Ent PK M Salt C)) :
    (S.implW mk L pk cs q sl).map (fun x => (x.1, x.2.1)) =
      S.implP false false 0 L pk cs q sl.1 := by
  rcases sl with ⟨st, l⟩
  simp only [implW, PMF.map_comp]
  cases q with
  | sign m =>
    change PMF.map (fun y => (y.1, y.2.1)) (S.signW mk L pk cs st m) =
      S.signImplP false false 0 L pk cs st m
    simp only [signW, signImplP]
    split_ifs
    · simp [PMF.pure_map]
    · exact loopW_proj _ _ m (S.trialW_proj mk pk cs m) L st
  | hash x =>
    change PMF.map (fun y => (y.1, y.2.1)) (hashW st x) = hashImpl false hashLazy st x
    simp only [hashImpl, hashW, hashLazy]
    by_cases h1 : st.ok = false
    · simp [h1, PMF.pure_map]
    · simp only [h1]
      cases List.lookup x st.tab with
      | some c => simp [PMF.pure_map]
      | none => simp [PMF.map_comp]; rfl

/-! ### The invariant of the logged game -/

namespace C7

lemma mem_pts_of_lookup_fx {x : PK × Salt × M} {c : C} :
    ∀ {l : List (Ent PK M Salt C)}, List.lookup x (l.filterMap fx) = some c → x ∈ l.map pt
  | [], h => by simp at h
  | e :: l, h => by
    rcases e with ⟨k, y, d⟩
    simp only [List.filterMap_cons, fx] at h
    split_ifs at h with hk
    · exact List.mem_cons_of_mem _ (mem_pts_of_lookup_fx h)
    · rw [List.lookup_cons] at h
      by_cases hxy : x = y
      · simp [hxy]
      · rw [beq_false_of_ne hxy] at h
        exact List.mem_cons_of_mem _ (mem_pts_of_lookup_fx h)

lemma mem_pts_of_lookup_map {x : PK × Salt × M} {c : C} :
    ∀ {l : List (Ent PK M Salt C)}, List.lookup x (l.map fun e => (e.2.1, e.2.2)) = some c →
      x ∈ l.map pt
  | [], h => by simp at h
  | e :: l, h => by
    rcases e with ⟨k, y, d⟩
    simp only [List.map_cons] at h
    rw [List.lookup_cons] at h
    by_cases hxy : x = y
    · simp [hxy]
    · rw [beq_false_of_ne hxy] at h
      exact List.mem_cons_of_mem _ (mem_pts_of_lookup_map h)

lemma lookup_fx_eq_none {x : PK × Salt × M} :
    ∀ {l : List (Ent PK M Salt C)}, List.lookup x (l.map fun e => (e.2.1, e.2.2)) = none →
      List.lookup x (l.filterMap fx) = none
  | [], _ => by simp
  | e :: l, h => by
    rcases e with ⟨k, y, d⟩
    simp only [List.map_cons] at h
    rw [List.lookup_cons] at h
    by_cases hxy : x = y
    · simp [hxy] at h
    · rw [beq_false_of_ne hxy] at h
      simp only [List.filterMap_cons, fx]
      split_ifs
      · exact lookup_fx_eq_none h
      · rw [List.lookup_cons, beq_false_of_ne hxy]; exact lookup_fx_eq_none h

lemma lookup_map_of_lookup_fx {x : PK × Salt × M} {c : C} :
    ∀ {l : List (Ent PK M Salt C)}, (l.map pt).Nodup → List.lookup x (l.filterMap fx) = some c →
      List.lookup x (l.map fun e => (e.2.1, e.2.2)) = some c
  | [], _, h => by simp at h
  | e :: l, hn, h => by
    rcases e with ⟨k, y, d⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.map_cons]
    rw [List.lookup_cons]
    simp only [List.filterMap_cons, fx] at h
    by_cases hxy : x = y
    · subst hxy
      split_ifs at h with hk
      · exact absurd (mem_pts_of_lookup_fx h) hn.1
      · rw [List.lookup_cons] at h
        simpa using h
    · rw [beq_false_of_ne hxy]
      split_ifs at h with hk
      · exact lookup_map_of_lookup_fx hn.2 h
      · rw [List.lookup_cons] at h
        rw [beq_false_of_ne hxy] at h
        exact lookup_map_of_lookup_fx hn.2 h

/-- The invariant of the logged `G₂`: no budget abort; before a collision abort the table and
`prog` of `G₂` are the accepted and hash entries of the log; a collision abort repeats a point
of the log. -/
def Inv (t : St PK M Salt C T × List (Ent PK M Salt C)) : Prop :=
  t.1.ovr = false ∧
    (t.1.coll = false → t.1.tab = t.2.filterMap fx ∧ t.1.prog = t.2.filterMap fp) ∧
    (t.1.coll = true → ¬ (t.2.map pt).Nodup)

lemma Inv.addSig {st : St PK M Salt C T} {l : List (Ent PK M Salt C)} (h : Inv (st, l)) (m : M)
    (σ : Salt × T) : Inv (st.addSig m σ, l) := h

lemma not_nodup_append {l : List (Ent PK M Salt C)} (w : List (Ent PK M Salt C))
    (h : ¬ (l.map pt).Nodup) : ¬ ((w ++ l).map pt).Nodup := by
  rw [List.map_append]
  exact fun hn => h (List.Nodup.of_append_right hn)

lemma Inv.append {st : St PK M Salt C T} {l : List (Ent PK M Salt C)} (h : Inv (st, l))
    (w : List (Ent PK M Salt C)) (hw : ∀ e ∈ w, e.1 = Knd.rej) : Inv (st, w ++ l) := by
  have hfx : (w ++ l).filterMap fx = l.filterMap fx := by
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun e he => by simp [fx, hw e he]]
    rfl
  have hfp : (w ++ l).filterMap fp = l.filterMap fp := by
    rw [List.filterMap_append, List.filterMap_eq_nil_iff.2 fun e he => by simp [fp, hw e he]]
    rfl
  exact ⟨h.1, fun hc => by rw [hfx, hfp]; exact h.2.1 hc, fun hc => not_nodup_append w (h.2.2 hc)⟩

end C7

open C7

/-- The two logs (`mkE`, `mkL`) record an accepted repetition in the same way. -/
def MkOK (mk : Bool → PK × Salt × M → C → Ent PK M Salt C) : Prop :=
  (∀ x c, mk true x c = (Knd.acc, x, c)) ∧ (∀ x c, (mk false x c).1 = Knd.rej)

lemma mkE_ok : MkOK (mkE (PK := PK) (M := M) (Salt := Salt) (C := C)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma mkL_ok : MkOK (mkL (PK := PK) (M := M) (Salt := Salt) (C := C)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma trialW_inv {mk : Bool → PK × Salt × M → C → Ent PK M Salt C} (hmk : MkOK mk) (pk : PK)
    (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T) (l : List (Ent PK M Salt C))
    (h : Inv (st, l)) : ∀ y ∈ (S.trialW mk pk cs m st).support, Inv (y.2.1, y.2.2 ++ l) := by
  intro y hy
  simp only [trialW, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨r, -, cv, -, rfl⟩ := hy
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  simp only [List.singleton_append]
  by_cases hs : S.short cv.2 = true
  · rw [hs, hmk.1]
    unfold outP
    simp only [hs, ↓reduceIte]
    cases hlk : List.lookup (pk, r, m) st.tab with
    | some c =>
      refine ⟨h1, fun h => by simp at h, fun _ => ?_⟩
      simp only [List.map_cons, List.nodup_cons, not_and_or, not_not]
      cases hc : st.coll
      · rw [(h2 hc).1] at hlk
        exact Or.inl (mem_pts_of_lookup_fx hlk)
      · exact Or.inr (h3 hc)
    | none =>
      refine ⟨h1, fun hc => ?_, fun hc => not_nodup_append [_] (h3 hc)⟩
      obtain ⟨ht, hp⟩ := h2 hc
      simp [ht, hp, fx, fp]
  · have hs' : S.short cv.2 = false := by simpa using hs
    rw [hs']
    unfold outP
    simp only [hs', Bool.false_eq_true, ↓reduceIte]
    exact Inv.append (st := st) ⟨h1, h2, h3⟩ [_] (by simp [hmk.2])

lemma loopW_inv (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)))
    (htr : ∀ st l, Inv (st, l) → ∀ y ∈ (tr st).support, Inv (y.2.1, y.2.2 ++ l)) (m : M) :
    ∀ ℓ st l, Inv (st, l) → ∀ z ∈ (loopW tr m ℓ st).support, Inv (z.2.1, z.2.2 ++ l)
  | 0, st, l, h, z, hz => by
    simp only [loopW, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h.addSig m default
  | ℓ + 1, st, l, h, z, hz => by
    rw [loopW_succ, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy' := htr st l h y hy
    rcases y with ⟨o, s, w⟩
    simp only [contW] at hz
    split_ifs at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hy'
    · cases o with
      | some σ =>
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
        subst hz
        exact hy'.addSig m σ
      | none =>
        simp only [PMF.support_map, Set.mem_image] at hz
        obtain ⟨z', hz', rfl⟩ := hz
        have := loopW_inv tr htr m ℓ s (w ++ l) hy' z' hz'
        simpa [List.append_assoc] using this

lemma implW_inv {mk : Bool → PK × Salt × M → C → Ent PK M Salt C} (hmk : MkOK mk) (L : ℕ)
    (pk : PK) (cs : PMF (C × V)) (q : Qry PK M Salt)
    (t : St PK M Salt C T × List (Ent PK M Salt C)) (h : Inv t) :
    ∀ x ∈ (S.implW mk L pk cs q t).support, Inv x.2 := by
  rcases t with ⟨st, l⟩
  intro x hx
  simp only [implW, PMF.support_map, Set.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  cases q with
  | sign m =>
    change y ∈ (S.signW mk L pk cs st m).support at hy
    unfold signW at hy
    split_ifs at hy
    · simp only [PMF.support_pure] at hy
      subst hy
      exact h
    · exact loopW_inv (S.trialW mk pk cs m) (S.trialW_inv hmk pk cs m) m L st l h y hy
  | hash x =>
    change y ∈ (hashW st x).support at hy
    unfold hashW at hy
    split_ifs at hy
    · simp only [PMF.support_pure] at hy
      subst hy
      exact h
    · split at hy
      · simp only [PMF.support_pure] at hy
        subst hy
        exact h
      · simp only [PMF.support_map] at hy
        obtain ⟨c, -, rfl⟩ := hy
        obtain ⟨h1, h2, h3⟩ := h
        dsimp only at h1 h2 h3
        refine ⟨h1, fun hc => ?_, fun hc => not_nodup_append [_] (h3 hc)⟩
        obtain ⟨ht, hp⟩ := h2 hc
        simp [ht, hp, fx, fp]

/-! ### Coupling with `G₁` -/

/-- The state of `G₁` rebuilt from the logged `G₂`: the table holds every logged point, `prog`
every repetition. -/
def stF (t : St PK M Salt C T × List (Ent PK M Salt C)) : St PK M Salt C T :=
  ⟨t.2.map fun e => (e.2.1, e.2.2), t.1.sgd, t.1.cnt, t.1.nh, false, false, t.2.filterMap fq⟩

lemma C7.Inv.ok {st : St PK M Salt C T} {l : List (Ent PK M Salt C)} (h : Inv (st, l))
    (hn : (l.map pt).Nodup) : st.ok = true := by
  have h1 : st.ovr = false := h.1
  have h2 : st.coll = false := by
    cases hc : st.coll
    · rfl
    · exact absurd hn (h.2.2 hc)
  simp [St.ok, h1, h2]

lemma contW_log (tr : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))) (m : M) (ℓ : ℕ)
    (y : Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C)) :
    ∀ z ∈ (contW tr m ℓ y).support, ∃ w, z.2.2 = w ++ y.2.2 := by
  intro z hz
  unfold contW at hz
  split_ifs at hz
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    exact ⟨[], by simp [hz]⟩
  · split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      exact ⟨[], by simp [hz]⟩
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨z', -, rfl⟩ := hz
      exact ⟨z'.2.2, rfl⟩

/-- The weight of a logged outcome: `g` of the rebuilt state while the logged points are
distinct, and `0` otherwise. -/
def wt {β : Type} (l : List (Ent PK M Salt C)) (g : β × St PK M Salt C T → ℝ≥0∞)
    (z : β × St PK M Salt C T × List (Ent PK M Salt C)) : ℝ≥0∞ :=
  if ((z.2.2 ++ l).map pt).Nodup then g (z.1, stF (z.2.1, z.2.2 ++ l)) else 0

lemma wt_eq_zero {β : Type} {l w : List (Ent PK M Salt C)} (g : β × St PK M Salt C T → ℝ≥0∞)
    (z : β × St PK M Salt C T × List (Ent PK M Salt C)) (hz : ∃ w', z.2.2 = w' ++ w)
    (h : ¬ ((w ++ l).map pt).Nodup) : wt l g z = 0 := by
  obtain ⟨w', hw'⟩ := hz
  unfold wt
  rw [hw', List.append_assoc]
  split_ifs with hc
  · exact absurd hc (not_nodup_append w' h)
  · rfl

/-- **One repetition loop of `G₁` dominates the logged loop of `G₂`.** -/
lemma loopE_dom (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T) (l : List (Ent PK M Salt C)), Inv (st, l) →
      (l.map pt).Nodup → ∀ g : (Salt × T) × St PK M Salt C T → ℝ≥0∞,
      ∑' z, loopW (S.trialW mkE pk cs m) m ℓ st z * wt l g z ≤
        ∑' y, signLoop true (S.trial true 0 pre pk cs m) m ℓ (stF (st, l)) y * g y
  | 0, st, l, hI, hN, g => by
    simp only [loopW, signLoop, tsum_pure_mul, wt, List.nil_append]
    split_ifs; exact le_rfl
  | ℓ + 1, st, l, hI, hN, g => by
    have hovr : st.ovr = false := hI.1
    have hcoll : st.coll = false := by
      cases hc : st.coll
      · rfl
      · exact absurd hN (hI.2.2 hc)
    have htab : st.tab = l.filterMap fx := (hI.2.1 hcoll).1
    rw [loopW_succ, tsum_bind_mul, tsum_signLoop_true_succ]
    simp only [trial, ↓reduceIte, trialCore, trialW, tsum_bind_mul]
    refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right ?_ _
    rw [tsum_map_mul]
    cases hlk : List.lookup (pk, r, m) (stF (st, l)).tab with
    | some c =>
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun cv => ?_) zero_le
      refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun z => ?_)
      by_cases hz : contW (S.trialW mkE pk cs m) m ℓ ((S.outP pk m st r cv).1,
          (S.outP pk m st r cv).2, [mkE (S.short cv.2) (pk, r, m) cv.1]) z = 0
      · simp [hz]
      · rw [wt_eq_zero g z (contW_log _ m ℓ _ z ((PMF.mem_support_iff _ _).2 hz)), mul_zero]
        simp only [List.singleton_append, List.map_cons, List.nodup_cons, not_and_or, not_not]
        exact Or.inl (mem_pts_of_lookup_map hlk)
    | none =>
      have hlk' : List.lookup (pk, r, m) st.tab = none := by
        rw [htab]; exact lookup_fx_eq_none hlk
      simp only [tsum_map_mul]
      refine ENNReal.tsum_le_tsum fun cv => mul_le_mul_right ?_ _
      by_cases hs : S.short cv.2 = true
      · have ho : S.outP pk m st r cv = (some (r, S.proj cv.2), { st with
            tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1,
            prog := (pk, r, m) :: st.prog }) := by
          simp [outP, hs, hlk']
        have hto : (S.trialOut pk m (stF (st, l)) r cv).1 = some (r, S.proj cv.2) := by
          simp [trialOut, hs]
        have hok' : ({ st with
            tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1,
            prog := (pk, r, m) :: st.prog } : St PK M Salt C T).ok = true := by
          simp [St.ok, hovr, hcoll]
        rw [ho, hto, hs]
        simp only [contW, hok', Bool.true_eq_false, ↓reduceIte, tsum_pure_mul, wt]
        split_ifs
        · refine le_of_eq (congrArg g ?_)
          simp [stF, mkE, hs, fq, St.addSig, trialOut]
        · exact zero_le
      · have hs' : S.short cv.2 = false := by simpa using hs
        have ho : S.outP pk m st r cv = (none, { st with cnt := st.cnt + 1 }) := by
          simp [outP, hs']
        have hto : (S.trialOut pk m (stF (st, l)) r cv).1 = none := by
          simp [trialOut, hs']
        have hok' : ({ st with cnt := st.cnt + 1 } : St PK M Salt C T).ok = true := by
          simp [St.ok, hovr, hcoll]
        rw [ho, hto, hs']
        simp only [contW, hok', Bool.true_eq_false, ↓reduceIte, tsum_map_mul]
        have hI' : Inv ({ st with cnt := st.cnt + 1 }, mkE false (pk, r, m) cv.1 :: l) :=
          Inv.append (st := st) hI [_] (by simp [mkE])
        have hF : stF ({ st with cnt := st.cnt + 1 }, mkE false (pk, r, m) cv.1 :: l) =
            (S.trialOut pk m (stF (st, l)) r cv).2 := by
          simp [stF, mkE, fq, trialOut]
        by_cases hN' : ((mkE false (pk, r, m) cv.1 :: l).map pt).Nodup
        · rw [← hF]
          refine le_trans (le_of_eq ?_) (loopE_dom pre pk cs m ℓ _ _ hI' hN' g)
          refine tsum_congr fun z => ?_
          simp [wt, List.append_assoc]
        · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun z => ?_) zero_le
          refine mul_eq_zero_of_right _ ?_
          exact wt_eq_zero (w := [mkE false (pk, r, m) cv.1]) g _ ⟨z.2.2, rfl⟩
            (by rw [List.singleton_append]; exact hN')

/-- **A hash query of `G₁` dominates the logged hash query of `G₂`.** -/
lemma hashE_dom (x : PK × Salt × M) (st : St PK M Salt C T) (l : List (Ent PK M Salt C))
    (hI : Inv (st, l)) (hN : (l.map pt).Nodup) (g : C × St PK M Salt C T → ℝ≥0∞) :
    ∑' z, hashW st x z * wt l g z ≤ ∑' y, hashLazy (stF (st, l)) x y * g y := by
  have hok := hI.ok hN
  have hcoll : st.coll = false := by
    cases hc : st.coll
    · rfl
    · exact absurd hN (hI.2.2 hc)
  have htab : st.tab = l.filterMap fx := (hI.2.1 hcoll).1
  unfold hashW hashLazy
  simp only [hok, Bool.true_eq_false, ↓reduceIte]
  cases hlk : List.lookup x st.tab with
  | some c =>
    have h1 : List.lookup x (stF (st, l)).tab = some c :=
      lookup_map_of_lookup_fx hN (htab ▸ hlk)
    simp only [h1, tsum_pure_mul, wt, List.nil_append]
    split_ifs; exact le_rfl
  | none =>
    cases hlk1 : List.lookup x (stF (st, l)).tab with
    | some c =>
      refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun z => ?_) zero_le
      by_cases hz : ((PMF.uniformOfFintype C).map fun c =>
          (c, { st with tab := (x, c) :: st.tab, nh := st.nh + 1 }, [(Knd.hash, x, c)])) z = 0
      · simp [hz]
      · refine mul_eq_zero_of_right _ ?_
        have hz' := (PMF.mem_support_iff _ _).2 hz
        rw [PMF.support_map] at hz'
        obtain ⟨c', -, rfl⟩ := hz'
        unfold wt
        split_ifs with hn
        · simp only [List.singleton_append, List.map_cons, List.nodup_cons] at hn
          exact absurd (mem_pts_of_lookup_map hlk1) hn.1
        · rfl
    | none =>
      rw [tsum_map_mul, tsum_map_mul]
      refine ENNReal.tsum_le_tsum fun c => mul_le_mul_right ?_ _
      unfold wt
      split_ifs
      · exact le_of_eq (congrArg g (by simp [stF, fq]))
      · exact zero_le

/-- **Every oracle call of `G₁` dominates the logged call of `G₂`.** -/
theorem stepE_dom (L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (q : Qry PK M Salt)
    (t : St PK M Salt C T × List (Ent PK M Salt C)) (hG : (t.2.map pt).Nodup) (hI : Inv t)
    (g : Ans PK M Salt C T q × St PK M Salt C T → ℝ≥0∞) :
    ∑' x, S.implW mkE L pk cs q t x * (if (x.2.2.map pt).Nodup then g (x.1, stF x.2) else 0) ≤
      ∑' y, S.impl true 0 L pre pk cs hashLazy q (stF t) y * g y := by
  rcases t with ⟨st, l⟩
  simp only [implW, tsum_map_mul]
  change ∑' y, S.stepW mkE L pk cs q st y * wt l g y ≤ _
  cases q with
  | sign m =>
    change ∑' y, S.signW mkE L pk cs st m y * wt l g y ≤
      ∑' y, S.signImpl true 0 L pre pk cs (stF (st, l)) m y * g y
    simp only [signW, hI.ok hG, Bool.true_eq_false, ↓reduceIte, signImpl, false_and]
    exact S.loopE_dom pre pk cs m L st l hI hG g
  | hash x =>
    change ∑' y, hashW st x y * wt l g y ≤
      ∑' y, hashImpl true hashLazy (stF (st, l)) x y * g y
    simp only [hashImpl, Bool.true_eq_false, false_and, ↓reduceIte]
    exact hashE_dom x st l hI hG g

/-! ### Deferred salts -/

lemma bind_map_comm {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  unfold PMF.map
  exact PMF.bind_comm p q fun a b => PMF.pure (f a b)

namespace C7

lemma fillL_append : ∀ w₁ w₂ : List (Ent PK M Salt C),
    fillL (w₁ ++ w₂) = (fillL w₁).bind fun l₁ => (fillL w₂).map (l₁ ++ ·)
  | [], w₂ => by
    simp only [List.nil_append, fillL, PMF.pure_bind]
    exact (PMF.map_id _).symm
  | e :: w₁, w₂ => by
    simp only [List.cons_append, fillL]
    rw [fillL_append w₁ w₂, PMF.bind_bind]
    congr 1; funext x
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext l₁
    simp only [Function.comp, PMF.map_comp]
    rfl

lemma fillL_singleton (e : Ent PK M Salt C) : fillL [e] = (fillE e).map fun x => [x] := by
  simp only [fillL, PMF.pure_map]
  rfl

end C7

/-- The two logs of a repetition: sampling the salt of a rejected repetition after the run gives
the log with the salt of the run. -/
lemma trialW_fill (pk : PK) (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T) :
    S.trialW mkE pk cs m st = (S.trialW mkL pk cs m st).bind
      fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l) := by
  have key : ∀ cv : C × V, ((PMF.uniformOfFintype Salt).bind fun r =>
      (fillL [mkL (S.short cv.2) (pk, r, m) cv.1]).map
        fun l => ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2, l)) =
      (PMF.uniformOfFintype Salt).map fun r => ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2,
        [mkE (S.short cv.2) (pk, r, m) cv.1]) := by
    intro cv
    by_cases hs : S.short cv.2 = true
    · simp only [hs, mkL, mkE, ↓reduceIte, fillL_singleton, fillE, reduceCtorEq, PMF.pure_map]
      rfl
    · have hs' : S.short cv.2 = false := by simpa using hs
      have ho : ∀ r, S.outP pk m st r cv = (none, { st with cnt := st.cnt + 1 }) := fun r => by
        simp [outP, hs']
      simp only [hs', mkL, mkE, Bool.false_eq_true, ↓reduceIte, fillL_singleton, fillE,
        PMF.map_comp, ho]
      exact PMF.bind_const _ _
  calc S.trialW mkE pk cs m st
      = cs.bind fun cv => (PMF.uniformOfFintype Salt).map fun r =>
          ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2,
            [mkE (S.short cv.2) (pk, r, m) cv.1]) := by
        unfold trialW
        exact bind_map_comm _ _ _
    _ = cs.bind fun cv => (PMF.uniformOfFintype Salt).bind fun r =>
          (fillL [mkL (S.short cv.2) (pk, r, m) cv.1]).map
            fun l => ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2, l) := by
        congr 1; funext cv; exact (key cv).symm
    _ = _ := by
        symm
        unfold trialW
        rw [PMF.bind_bind]
        simp only [PMF.bind_map]
        rw [PMF.bind_comm]
        rfl

lemma loopW_fill (trE trL : St PK M Salt C T →
      PMF (Option (Salt × T) × St PK M Salt C T × List (Ent PK M Salt C))) (m : M)
    (htr : ∀ st, trE st = (trL st).bind fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l)) :
    ∀ ℓ st, loopW trE m ℓ st =
      (loopW trL m ℓ st).bind fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l)
  | 0, st => by
    simp only [loopW, PMF.pure_bind, fillL, PMF.pure_map]
  | ℓ + 1, st => by
    rw [loopW_succ, loopW_succ, htr st, PMF.bind_bind, PMF.bind_bind]
    congr 1; funext y
    rcases y with ⟨o, s, w⟩
    rw [PMF.bind_map]
    simp only [Function.comp_def, contW]
    by_cases hs : s.ok = false
    · simp only [hs, ↓reduceIte, PMF.pure_bind]
      rfl
    · have hs' : s.ok = true := by simpa using hs
      simp only [hs', Bool.true_eq_false, ↓reduceIte]
      cases o with
      | some σ =>
        simp only [PMF.pure_bind]
        rfl
      | none =>
        simp only
        rw [loopW_fill trE trL m htr ℓ s, PMF.bind_map]
        simp only [Function.comp_def, fillL_append, PMF.map_bind, PMF.map_comp]
        calc ((fillL w).bind fun l => (loopW trL m ℓ s).bind fun z =>
              (fillL z.2.2).map
                ((fun z' => (z'.1, z'.2.1, z'.2.2 ++ l)) ∘ fun l' => (z.1, z.2.1, l')))
            = (loopW trL m ℓ s).bind fun z => (fillL w).bind fun l =>
              (fillL z.2.2).map
                ((fun z' => (z'.1, z'.2.1, z'.2.2 ++ l)) ∘ fun l' => (z.1, z.2.1, l')) :=
              PMF.bind_comm _ _ _
          _ = _ := by
            congr 1; funext z
            rw [bind_map_comm]
            rfl

lemma stepW_fill (L : ℕ) (pk : PK) (cs : PMF (C × V)) (q : Qry PK M Salt)
    (st : St PK M Salt C T) :
    S.stepW mkE L pk cs q st = (S.stepW mkL L pk cs q st).bind
      fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l) := by
  cases q with
  | sign m =>
    change S.signW mkE L pk cs st m = (S.signW mkL L pk cs st m).bind
      fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l)
    unfold signW
    split_ifs
    · simp only [PMF.pure_bind, fillL, PMF.pure_map]
    · exact loopW_fill _ _ m (S.trialW_fill pk cs m) L st
  | hash x =>
    change hashW st x = (hashW st x).bind fun y => (fillL y.2.2).map fun l => (y.1, y.2.1, l)
    unfold hashW
    split_ifs
    · simp only [PMF.pure_bind, fillL, PMF.pure_map]
    · split
      · simp only [PMF.pure_bind, fillL, PMF.pure_map]
      · rw [PMF.bind_map]
        simp only [Function.comp_def, fillL_singleton, fillE, reduceCtorEq, ↓reduceIte,
          PMF.pure_map]
        rfl

/-- Sample the salts of the rejected entries of the log. -/
def fillS (t : St PK M Salt C T × List (Ent PK M Salt C)) :
    PMF (St PK M Salt C T × List (Ent PK M Salt C)) :=
  (fillL t.2).map fun l => (t.1, l)

lemma implW_fill (L : ℕ) (pk : PK) (cs : PMF (C × V)) (q : Qry PK M Salt)
    (t : St PK M Salt C T × List (Ent PK M Salt C)) :
    (fillS t).bind (S.implW mkE L pk cs q) =
      (S.implW mkL L pk cs q t).bind fun x => (fillS x.2).map fun s => (x.1, s) := by
  rcases t with ⟨st, w⟩
  simp only [fillS, implW, PMF.bind_map, Function.comp_def]
  rw [S.stepW_fill]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, fillL_append]
  rw [PMF.bind_comm]
  congr 1; funext y
  rw [bind_map_comm]

/-- **The logged `G₂` is the lazy one followed by sampling the deferred salts.** -/
theorem run_implW_fill (L : ℕ) (pk : PK) (cs : PMF (C × V)) {α : Type}
    (tr : OC (Qry PK M Salt) (Ans PK M Salt C T) α) :
    run (S.implW mkE L pk cs) tr (St.init, []) =
      (run (S.implW mkL L pk cs) tr (St.init, [])).bind
        fun x => (fillS x.2).map fun s => (x.1, s) := by
  have h := run_fill _ _ fillS (S.implW_fill L pk cs) tr (St.init, [])
  simp only [fillS, fillL, PMF.pure_map, PMF.pure_bind] at h
  exact h

/-! ### Collision probabilities of the deferred salts -/

namespace C7

/-- `1/|Salt|`. -/
abbrev κ (Salt : Type) [Fintype Salt] : ℝ≥0∞ := (Fintype.card Salt : ℝ≥0∞)⁻¹

/-- The probability that the filled log repeats a point. -/
def Vd (w : List (Ent PK M Salt C)) : ℝ≥0∞ := (fillL w).toOuterMeasure {l | ¬ (l.map pt).Nodup}

/-- The probability that the filled log contains the point `y`. -/
def Pd (w : List (Ent PK M Salt C)) (y : PK × Salt × M) : ℝ≥0∞ :=
  (fillL w).toOuterMeasure {l | y ∈ l.map pt}

lemma fillL_length : ∀ (w l : List (Ent PK M Salt C)), l ∈ (fillL w).support →
    l.length = w.length
  | [], l, hl => by
    simp only [fillL, PMF.support_pure, Set.mem_singleton_iff] at hl
    simp [hl]
  | e :: w, l, hl => by
    simp only [fillL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hl
    obtain ⟨x, -, l', hl', rfl⟩ := hl
    simp [fillL_length w l' hl']

lemma unif_pt_le (pk : PK) (m : M) (y : PK × Salt × M) :
    (PMF.uniformOfFintype Salt).toOuterMeasure {r | (pk, r, m) = y} ≤ κ Salt := by
  calc _ ≤ (PMF.uniformOfFintype Salt).toOuterMeasure {y.2.1} :=
        MeasureTheory.measure_mono fun r (hr : (pk, r, m) = y) => by
          rw [Set.mem_singleton_iff, ← hr]
    _ = κ Salt := by rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

lemma unif_mem_le (pk : PK) (m : M) : ∀ l : List (PK × Salt × M),
    (PMF.uniformOfFintype Salt).toOuterMeasure {r | (pk, r, m) ∈ l} ≤ l.length * κ Salt
  | [] => by simp
  | y :: l => by
    calc _ ≤ (PMF.uniformOfFintype Salt).toOuterMeasure ({r | (pk, r, m) = y} ∪
          {r | (pk, r, m) ∈ l}) := MeasureTheory.measure_mono fun r hr => by
            simpa using hr
      _ ≤ κ Salt + l.length * κ Salt :=
          (MeasureTheory.measure_union_le _ _).trans (add_le_add (unif_pt_le pk m y)
            (unif_mem_le pk m l))
      _ = (y :: l).length * κ Salt := by simp [add_mul, add_comm]

lemma Vd_cons (e : Ent PK M Salt C) (w : List (Ent PK M Salt C)) :
    Vd (e :: w) ≤ Vd w + ∑' x, fillE e x * Pd w (pt x) := by
  unfold Vd Pd
  rw [fillL, PMF.toOuterMeasure_bind_apply]
  calc ∑' x, fillE e x * ((fillL w).map (x :: ·)).toOuterMeasure {l | ¬ (l.map pt).Nodup}
      ≤ ∑' x, fillE e x * ((fillL w).toOuterMeasure {l | pt x ∈ l.map pt} +
          (fillL w).toOuterMeasure {l | ¬ (l.map pt).Nodup}) := by
        refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
        rw [PMF.toOuterMeasure_map_apply]
        refine (MeasureTheory.measure_mono fun l hl => ?_).trans
          (MeasureTheory.measure_union_le _ _)
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_cons, List.nodup_cons,
          not_and_or, not_not] at hl
        exact hl
    _ = _ := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, add_comm]

lemma Pd_le (y : PK × Salt × M) : ∀ w : List (Ent PK M Salt C),
    (∀ e ∈ w, e.1 ≠ Knd.rej → pt e ≠ y) →
      Pd w y ≤ (w.countP fun e => decide (e.1 = Knd.rej)) * κ Salt
  | [], _ => by simp [Pd, fillL]
  | e :: w, h => by
    unfold Pd
    rw [fillL, PMF.toOuterMeasure_bind_apply]
    calc ∑' x, fillE e x * ((fillL w).map (x :: ·)).toOuterMeasure {l | y ∈ l.map pt}
        ≤ ∑' x, fillE e x * ({x' : Ent PK M Salt C | pt x' = y}.indicator 1 x + Pd w y) := by
          refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right ?_ _
          rw [PMF.toOuterMeasure_map_apply]
          by_cases hx : pt x = y
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte, Pi.one_apply]
            exact (toOuterMeasure_le_one _ _).trans le_self_add
          · simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte, zero_add, Pd]
            refine MeasureTheory.measure_mono fun l hl => ?_
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_cons, List.mem_cons] at hl
            exact hl.resolve_left (Ne.symm hx)
      _ = (fillE e).toOuterMeasure {x' | pt x' = y} + Pd w y := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
          congr 1
          refine tsum_congr fun x => ?_
          simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
          split_ifs <;> simp
      _ ≤ (if e.1 = Knd.rej then κ Salt else 0) +
            (w.countP fun e => decide (e.1 = Knd.rej)) * κ Salt := by
          refine add_le_add ?_ (Pd_le y w fun e' he' => h e' (List.mem_cons_of_mem _ he'))
          unfold fillE
          split_ifs with hk
          · rw [PMF.toOuterMeasure_map_apply]
            exact unif_pt_le _ _ y
          · rw [PMF.toOuterMeasure_pure_apply]
            simp [h e List.mem_cons_self hk]
      _ = _ := by
          by_cases hk : e.1 = Knd.rej <;> simp [hk, add_mul, add_comm]

lemma avg_Pd_le (pk : PK) (m : M) (w : List (Ent PK M Salt C)) :
    ∑' r, (PMF.uniformOfFintype Salt) r * Pd w (pk, r, m) ≤ w.length * κ Salt := by
  unfold Pd
  simp_rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  calc ∑' l, ∑' r, (PMF.uniformOfFintype Salt) r *
        {l : List (Ent PK M Salt C) | (pk, r, m) ∈ l.map pt}.indicator (fillL w) l
      = ∑' l, fillL w l * (PMF.uniformOfFintype Salt).toOuterMeasure
          {r | (pk, r, m) ∈ l.map pt} := by
        refine tsum_congr fun l => ?_
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun r => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split_ifs <;> simp [mul_comm]
    _ ≤ ∑' l, fillL w l * (w.length * κ Salt) := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        by_cases hl : fillL w l = 0
        · simp [hl]
        · refine mul_le_mul_right ?_ _
          have := unif_mem_le pk m (l.map pt)
          rwa [List.length_map, fillL_length w l ((PMF.mem_support_iff _ _).2 hl)] at this
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ### The potential -/

/-- `∑_{i < q_s} (i + 1 - p)/p²`, which is `q_s (q_s + 1)/(2p²) - q_s/p`. It bounds the expected
number of pairs of repetitions in `q_s` signing queries. -/
def Phi2 (p : ℝ≥0∞) (qs : ℕ) : ℝ≥0∞ := ∑ i ∈ Finset.range qs, ((i : ℝ≥0∞) + (1 - p)) * p⁻¹ ^ 2

/-- The potential for pairs of repetitions, with `n` repetitions so far. -/
def PhiT (p : ℝ≥0∞) (qs n : ℕ) : ℝ≥0∞ := (n : ℝ≥0∞) * qs * p⁻¹ + Phi2 p qs

/-- The potential for pairs of a hash query and a repetition, with `h` fresh hash queries and
`u` rejected repetitions so far. -/
def PhiH (p : ℝ≥0∞) (qs qh h u : ℕ) : ℝ≥0∞ :=
  (h : ℝ≥0∞) * qs * p⁻¹ + (qh : ℝ≥0∞) * u + (qh : ℝ≥0∞) * qs * p⁻¹

lemma PhiT_mono (p : ℝ≥0∞) (n : ℕ) {qs qs' : ℕ} (h : qs ≤ qs') : PhiT p qs n ≤ PhiT p qs' n := by
  unfold PhiT Phi2
  gcongr

lemma PhiH_mono (p : ℝ≥0∞) (h u : ℕ) {qs qs' qh qh' : ℕ} (hs : qs ≤ qs') (hh : qh ≤ qh') :
    PhiH p qs qh h u ≤ PhiH p qs' qh' h u := by
  unfold PhiH
  gcongr

lemma real_trial_arith (p n s h u qh F : ℝ) (hp : 0 < p) (hqh : 0 ≤ qh) :
    (n + h) + p * ((n + 1) * s * p⁻¹ + F + (h * s * p⁻¹ + qh * u + qh * s * p⁻¹)) +
      (1 - p) * ((n + 1) * (s + 1) * p⁻¹ + (F + (s + (1 - p)) * (p⁻¹) ^ 2) +
        (h * (s + 1) * p⁻¹ + qh * (u + 1) + qh * (s + 1) * p⁻¹)) ≤
      n * (s + 1) * p⁻¹ + (F + (s + (1 - p)) * (p⁻¹) ^ 2) +
        (h * (s + 1) * p⁻¹ + qh * u + qh * (s + 1) * p⁻¹) := by
  have key : n * (s + 1) * p⁻¹ + (F + (s + (1 - p)) * (p⁻¹) ^ 2) +
        (h * (s + 1) * p⁻¹ + qh * u + qh * (s + 1) * p⁻¹) -
      ((n + h) + p * ((n + 1) * s * p⁻¹ + F + (h * s * p⁻¹ + qh * u + qh * s * p⁻¹)) +
        (1 - p) * ((n + 1) * (s + 1) * p⁻¹ + (F + (s + (1 - p)) * (p⁻¹) ^ 2) +
          (h * (s + 1) * p⁻¹ + qh * (u + 1) + qh * (s + 1) * p⁻¹))) = qh * p := by
    field_simp
    ring
  nlinarith [mul_nonneg hqh hp.le]

/-- **One repetition does not increase the potential on average.** With `n` repetitions and `h`
fresh hash queries so far, a repetition adds `n + h` to the expected number of pairs; it is
accepted with probability at least `p`. -/
lemma trial_arith (p : ℝ≥0∞) (hp1 : p ≤ 1) (s n h u qh : ℕ) :
    ((n + h : ℕ) : ℝ≥0∞) + p * (PhiT p s (n + 1) + PhiH p s qh h u) +
      (1 - p) * (PhiT p (s + 1) (n + 1) + PhiH p (s + 1) qh h (u + 1)) ≤
      PhiT p (s + 1) n + PhiH p (s + 1) qh h u := by
  by_cases hp0 : p = 0
  · subst hp0
    have : PhiT 0 (s + 1) n = ⊤ := by
      simp [PhiT, Phi2]
    rw [this, top_add]
    exact le_top
  · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
    unfold PhiT
    rw [Phi2, Phi2, Finset.sum_range_succ]
    generalize hF : ∑ i ∈ Finset.range s, ((i : ℝ≥0∞) + (1 - p)) * p⁻¹ ^ 2 = F
    have hFt : F ≠ ⊤ := by
      rw [← hF]
      exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (by simp [ENNReal.sub_eq_top_iff])
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hp0))
    lift p to ℝ≥0 using hpt
    lift F to ℝ≥0 using hFt
    have hp0' : p ≠ 0 := by exact_mod_cast hp0
    have hp1' : p ≤ 1 := by exact_mod_cast hp1
    rw [← ENNReal.coe_inv hp0', ← ENNReal.coe_one, ← ENNReal.coe_sub]
    unfold PhiH
    rw [← ENNReal.coe_inv hp0']
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hp1']
    exact real_trial_arith p n s h u qh F (by positivity) (by positivity)

lemma real_sum_range (n : ℕ) (c : ℝ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + c) = n * (n - 1) / 2 + n * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The potential at the start** is at most the paper's
`((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s`: it is `Q_s (Q_s + 1)/(2p²) + Q_H Q_s/p`. -/
lemma final_arith (p : ℝ≥0∞) (hp1 : p ≤ 1) (Qs QH : ℕ) :
    PhiT p Qs 0 + PhiH p Qs (QH + 1) 0 0 ≤
      (((Qs : ℝ≥0∞) + 1) / (2 * p ^ 2) + 2 * (QH : ℝ≥0∞) / p) * (Qs : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos Qs with hQ | hQ
  · subst hQ
    simp [PhiT, PhiH, Phi2]
  by_cases hp0 : p = 0
  · subst hp0
    have : ((Qs : ℝ≥0∞) + 1) / (2 * (0 : ℝ≥0∞) ^ 2) = ⊤ := by simp [ENNReal.div_eq_top]
    rw [this, top_add, ENNReal.top_mul (by exact_mod_cast hQ.ne')]
    exact le_top
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
  lift p to ℝ≥0 using hpt
  have hp0' : p ≠ 0 := by exact_mod_cast hp0
  have hp1' : p ≤ 1 := by exact_mod_cast hp1
  unfold PhiT PhiH Phi2
  rw [← ENNReal.coe_inv hp0', ← ENNReal.coe_one, ← ENNReal.coe_sub,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← ENNReal.coe_inv hp0',
    show (2 : ℝ≥0∞) * (p : ℝ≥0∞) ^ 2 = ((2 * p ^ 2 : ℝ≥0) : ℝ≥0∞) by push_cast; ring,
    ← ENNReal.coe_inv (by positivity)]
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub hp1']
  rw [← Finset.sum_mul, real_sum_range]
  have hp : (0 : ℝ) < p := by positivity
  have key : ((QH : ℝ) + 1) * Qs * (p : ℝ)⁻¹ + (Qs * (Qs - 1) / 2 + Qs * (1 - p)) * ((p : ℝ)⁻¹) ^ 2
      = ((2 * (p : ℝ) ^ 2)⁻¹ * (Qs + 1) + (p : ℝ)⁻¹ * (2 * QH)) * Qs - QH * Qs * (p : ℝ)⁻¹ := by
    field_simp
    ring
  have h2 : (0 : ℝ) ≤ QH * Qs * (p : ℝ)⁻¹ := by positivity
  nlinarith [key, h2]

/-- The number of repetitions in a log. -/
def nT (w : List (Ent PK M Salt C)) : ℕ := w.countP fun e => decide (e.1 ≠ Knd.hash)

/-- The number of fresh hash queries in a log. -/
def nH (w : List (Ent PK M Salt C)) : ℕ := w.countP fun e => decide (e.1 = Knd.hash)

/-- The number of rejected repetitions in a log. -/
def nR (w : List (Ent PK M Salt C)) : ℕ := w.countP fun e => decide (e.1 = Knd.rej)

lemma length_eq_nT_add_nH (w : List (Ent PK M Salt C)) : w.length = nT w + nH w := by
  simpa [nT, nH, add_comm] using
    List.length_eq_countP_add_countP (fun e : Ent PK M Salt C => decide (e.1 = Knd.hash)) (l := w)

/-- The potential of a lazy log with `q_s` signing and `q_h` hash queries to go. -/
def Phi (p : ℝ≥0∞) (qs qh : ℕ) (w : List (Ent PK M Salt C)) : ℝ≥0∞ :=
  PhiT p qs (nT w) + PhiH p qs qh (nH w) (nR w)

/-- The probability that the filled log repeats a point, plus the potential. -/
def PsiW (p : ℝ≥0∞) (qs qh : ℕ) (w : List (Ent PK M Salt C)) : ℝ≥0∞ :=
  Vd w + Phi p qs qh w * κ Salt

lemma PsiW_mono (p : ℝ≥0∞) (w : List (Ent PK M Salt C)) {qs qh qs' qh' : ℕ} (hs : qs ≤ qs')
    (hh : qh ≤ qh') : PsiW p qs qh w ≤ PsiW p qs' qh' w := by
  unfold PsiW Phi
  gcongr
  · exact PhiT_mono p _ hs
  · exact PhiH_mono p _ _ hs hh

lemma lookup_fx_none {x : PK × Salt × M} : ∀ {w : List (Ent PK M Salt C)},
    List.lookup x (w.filterMap fx) = none → ∀ e ∈ w, e.1 ≠ Knd.rej → pt e ≠ x
  | [], _, e, he, _ => by simp at he
  | e' :: w, h, e, he, hk => by
    rcases e' with ⟨k, y, d⟩
    simp only [List.filterMap_cons, fx] at h
    rcases List.mem_cons.1 he with rfl | he
    · simp only [hk, ↓reduceIte] at h
      rw [List.lookup_cons] at h
      intro hxy
      simp only [pt] at hxy
      subst hxy
      simp at h
    · split_ifs at h
      · exact lookup_fx_none h e he hk
      · rw [List.lookup_cons] at h
        by_cases hxy : x = y
        · subst hxy; simp at h
        · rw [beq_false_of_ne hxy] at h
          exact lookup_fx_none h e he hk

end C7

/-- **One lazy repetition does not increase the potential on average**, if it is accepted with
probability at least `p`. -/
lemma trialL_pot (pk : PK) (cs : PMF (C × V)) (m : M) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hacc : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (qs qh : ℕ)
    (w : List (Ent PK M Salt C)) :
    ∑' r, (PMF.uniformOfFintype Salt) r * ∑' cv, cs cv *
        PsiW p (if S.short cv.2 then qs else qs + 1) qh (mkL (S.short cv.2) (pk, r, m) cv.1 :: w) ≤
      PsiW p (qs + 1) qh w := by
  set A := PhiT p qs (nT w + 1) + PhiH p qs qh (nH w) (nR w)
  set B := PhiT p (qs + 1) (nT w + 1) + PhiH p (qs + 1) qh (nH w) (nR w + 1)
  set avg := ∑' r', (PMF.uniformOfFintype Salt) r' * Pd w (pk, r', m)
  have hPhi : ∀ (b : Bool) (r : Salt) (c : C),
      Phi p (if b then qs else qs + 1) qh (mkL b (pk, r, m) c :: w) = if b then A else B := by
    intro b r c
    cases b <;> simp [Phi, mkL, nT, nH, nR, A, B]
  have hV : ∀ (b : Bool) (r : Salt) (c : C),
      Vd (mkL b (pk, r, m) c :: w) ≤ Vd w + if b then Pd w (pk, r, m) else avg := by
    intro b r c
    refine (Vd_cons _ w).trans (add_le_add_right (le_of_eq ?_) _)
    cases b
    · simp only [mkL, Bool.false_eq_true, ↓reduceIte, fillE, tsum_map_mul]
      rfl
    · simp only [mkL, ↓reduceIte, fillE, reduceCtorEq, tsum_pure_mul]
  have hAB : A ≤ B := add_le_add (PhiT_mono p _ (Nat.le_succ qs))
    (by unfold PhiH; gcongr <;> simp)
  have hE : ∑' cv, cs cv * (if S.short cv.2 then A else B) ≤ p * A + (1 - p) * B := by
    classical
    exact tsum_ite_le cs {cv | S.short cv.2 = true} hacc hAB
  have hsw : ∀ f : Salt → C × V → ℝ≥0∞,
      ∑' r, (PMF.uniformOfFintype Salt) r * ∑' cv, cs cv * f r cv =
      ∑' cv, cs cv * ∑' r, (PMF.uniformOfFintype Salt) r * f r cv := by
    intro f
    simp_rw [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun cv => tsum_congr fun r => by ring
  calc ∑' r, (PMF.uniformOfFintype Salt) r * ∑' cv, cs cv *
        PsiW p (if S.short cv.2 then qs else qs + 1) qh (mkL (S.short cv.2) (pk, r, m) cv.1 :: w)
      ≤ ∑' r, (PMF.uniformOfFintype Salt) r * ∑' cv, cs cv *
          (((if S.short cv.2 then Pd w (pk, r, m) else avg) +
            (if S.short cv.2 then A else B) * κ Salt) + Vd w) := by
        refine ENNReal.tsum_le_tsum fun r => mul_le_mul_right
          (ENNReal.tsum_le_tsum fun cv => mul_le_mul_right ?_ _) _
        unfold PsiW
        rw [hPhi]
        calc Vd (mkL (S.short cv.2) (pk, r, m) cv.1 :: w) + (if S.short cv.2 then A else B) * κ Salt
            ≤ (Vd w + if S.short cv.2 then Pd w (pk, r, m) else avg) +
                (if S.short cv.2 then A else B) * κ Salt := add_le_add_left (hV _ r _) _
          _ = _ := by ring
    _ = ∑' cv, cs cv * (avg + (if S.short cv.2 then A else B) * κ Salt) + Vd w := by
        simp_rw [tsum_pmf_mul_add]
        rw [hsw]
        congr 1
        refine tsum_congr fun cv => congrArg _ ?_
        by_cases hs : S.short cv.2 = true
        · simp only [hs, ↓reduceIte]
          rw [tsum_pmf_mul_add]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ = ((∑' cv, cs cv * (if S.short cv.2 then A else B)) * κ Salt + avg) + Vd w := by
        congr 1
        calc ∑' cv, cs cv * (avg + (if S.short cv.2 then A else B) * κ Salt)
            = ∑' cv, cs cv * ((if S.short cv.2 then A else B) * κ Salt + avg) :=
              tsum_congr fun cv => by rw [add_comm avg]
          _ = ∑' cv, cs cv * ((if S.short cv.2 then A else B) * κ Salt) + avg :=
              tsum_pmf_mul_add _ _ _
          _ = _ := by
              rw [← ENNReal.tsum_mul_right]
              simp_rw [mul_assoc]
    _ ≤ ((p * A + (1 - p) * B) * κ Salt + w.length * κ Salt) + Vd w := by
        gcongr
        exact avg_Pd_le pk m w
    _ = Vd w + (((nT w + nH w : ℕ) : ℝ≥0∞) + p * A + (1 - p) * B) * κ Salt := by
        rw [length_eq_nT_add_nH]
        push_cast
        ring
    _ ≤ PsiW p (qs + 1) qh w := by
        unfold PsiW Phi
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (trial_arith p hp1 qs (nT w) (nH w) (nR w) qh) zero_le)

/-- **The lazy repeat loop does not increase the potential on average.** -/
lemma loopL_pot (pk : PK) (cs : PMF (C × V)) (m : M) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hacc : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) (qs qh : ℕ) :
    ∀ (ℓ : ℕ) (st : St PK M Salt C T) (w : List (Ent PK M Salt C)),
      ∑' z, loopW (S.trialW mkL pk cs m) m ℓ st z * PsiW p qs qh (z.2.2 ++ w) ≤
        PsiW p (qs + 1) qh w
  | 0, st, w => by
    simp only [loopW, tsum_pure_mul, List.nil_append]
    exact PsiW_mono p w (Nat.le_succ qs) le_rfl
  | ℓ + 1, st, w => by
    rw [loopW_succ, tsum_bind_mul]
    rw [show S.trialW mkL pk cs m st = (PMF.uniformOfFintype Salt).bind fun r => cs.map fun cv =>
      ((S.outP pk m st r cv).1, (S.outP pk m st r cv).2, [mkL (S.short cv.2) (pk, r, m) cv.1])
      from rfl, tsum_bind_mul]
    simp_rw [tsum_map_mul]
    refine le_trans (ENNReal.tsum_le_tsum fun r => mul_le_mul_right
      (ENNReal.tsum_le_tsum fun cv => mul_le_mul_right ?_ _) _)
      (S.trialL_pot pk cs m hp1 hacc qs qh w)
    have hmono : PsiW p qs qh (mkL (S.short cv.2) (pk, r, m) cv.1 :: w) ≤
        PsiW p (if S.short cv.2 then qs else qs + 1) qh (mkL (S.short cv.2) (pk, r, m) cv.1 :: w) :=
      PsiW_mono p _ (by split_ifs <;> omega) le_rfl
    have hsh := S.outP_short pk m st r cv
    rcases ho : S.outP pk m st r cv with ⟨o, s'⟩
    rw [ho] at hsh
    by_cases hok : s'.ok = false
    · simp only [contW, hok, ↓reduceIte, tsum_pure_mul, List.singleton_append]
      exact hmono
    · have hok' : s'.ok = true := by simpa using hok
      simp only [contW, hok', Bool.true_eq_false, ↓reduceIte]
      cases o with
      | some σ =>
        simp only [tsum_pure_mul, List.singleton_append]
        exact hmono
      | none =>
        have hs : S.short cv.2 = false := by
          by_contra hs
          rcases hsh (by simpa using hs) with ⟨σ, hσ⟩ | h
          · simp at hσ
          · exact hok h
        simp only [tsum_map_mul, List.append_assoc, List.singleton_append, hs,
          Bool.false_eq_true, ↓reduceIte]
        exact loopL_pot pk cs m hp1 hacc qs qh ℓ s' _

/-- **A lazy hash query does not increase the potential on average.** A fresh point hits one of
the `u` rejected entries with probability at most `u/|Salt|`; by the invariant it hits no other
entry. -/
lemma hashL_pot (x : PK × Salt × M) (st : St PK M Salt C T) (w : List (Ent PK M Salt C))
    (hI : Inv (st, w)) (p : ℝ≥0∞) (qs qh : ℕ) :
    ∑' z, hashW st x z * PsiW p qs qh (z.2.2 ++ w) ≤ PsiW p qs (qh + 1) w := by
  unfold hashW
  split_ifs with hok
  · rw [tsum_pure_mul, List.nil_append]
    exact PsiW_mono p w le_rfl (Nat.le_succ qh)
  · have hok' : st.ok = true := by simpa using hok
    have hcoll : st.coll = false := by
      simp only [St.ok, Bool.and_eq_true, Bool.not_eq_true'] at hok'
      exact hok'.2
    have htab : st.tab = w.filterMap fx := (hI.2.1 hcoll).1
    cases hlk : List.lookup x st.tab with
    | some c =>
      simp only [tsum_pure_mul, List.nil_append]
      exact PsiW_mono p w le_rfl (Nat.le_succ qh)
    | none =>
      simp only [tsum_map_mul]
      refine tsum_mul_le_of_le _ fun c _ => ?_
      have hfree := lookup_fx_none (htab ▸ hlk)
      have hV : Vd ((Knd.hash, x, c) :: w) ≤ Vd w + nR w * κ Salt := by
        refine (Vd_cons _ w).trans (add_le_add le_rfl ?_)
        simp only [fillE, reduceCtorEq, ↓reduceIte, tsum_pure_mul]
        exact Pd_le x w hfree
      unfold PsiW
      rw [List.singleton_append]
      calc Vd ((Knd.hash, x, c) :: w) + Phi p qs qh ((Knd.hash, x, c) :: w) * κ Salt
          ≤ (Vd w + nR w * κ Salt) + Phi p qs qh ((Knd.hash, x, c) :: w) * κ Salt :=
            add_le_add hV le_rfl
        _ = Vd w + Phi p qs (qh + 1) w * κ Salt := by
            simp only [Phi, PhiH, nT, nH, nR, List.countP_cons, reduceCtorEq, decide_false,
              decide_true, decide_not, Bool.not_true, Bool.false_eq_true, ↓reduceIte, add_zero]
            push_cast
            ring

/-- **The expected probability that the filled lazy log repeats a point** is at most the
initial potential. -/
theorem lazy_bound (L : ℕ) (pk : PK) (cs : PMF (C × V)) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hacc : p ≤ cs.toOuterMeasure {cv | S.short cv.2 = true}) {α : Type} {Qs QH : ℕ}
    {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α} (ht : Bounded Qry.isSign Qs QH t) :
    ∑' x, run (S.implW mkL L pk cs) t (St.init, []) x * Vd x.2.2 ≤
      PsiW p Qs QH ([] : List (Ent PK M Salt C)) := by
  refine run_exp_le Qry.isSign (S.implW mkL L pk cs) Inv (fun t => Vd t.2)
    (fun qs qh t => PsiW p qs qh t.2)
    (fun q t x ht hx => S.implW_inv mkL_ok L pk cs q t ht x ((PMF.mem_support_iff _ _).2 hx))
    (fun qs qh qs' qh' t hs hh => PsiW_mono p t.2 hs hh)
    (fun qs qh t _ => le_self_add) ?_ ?_ ht (St.init, []) ?_
  · intro q t qs qh hI hq
    cases q with
    | hash x => simp [Qry.isSign] at hq
    | sign m =>
      rcases t with ⟨st, w⟩
      change ∑' x, ((S.signW mkL L pk cs st m).map fun y => (y.1, (y.2.1, y.2.2 ++ w))) x *
        PsiW p qs qh x.2.2 ≤ _
      rw [tsum_map_mul]
      unfold signW
      split_ifs
      · rw [tsum_pure_mul, List.nil_append]
        exact PsiW_mono p w (Nat.le_succ qs) le_rfl
      · exact S.loopL_pot pk cs m hp1 hacc qs qh L st w
  · intro q t qs qh hI hq
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x =>
      rcases t with ⟨st, w⟩
      change ∑' z, ((hashW st x).map fun y => (y.1, (y.2.1, y.2.2 ++ w))) z *
        PsiW p qs qh z.2.2 ≤ _
      rw [tsum_map_mul]
      exact hashL_pot x st w hI p qs qh
  · exact ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp [St.init] at h⟩

/-! ### The events -/

namespace C7

lemma exists_of_lookup_fx {x : PK × Salt × M} {c : C} :
    ∀ {l : List (Ent PK M Salt C)}, List.lookup x (l.filterMap fx) = some c →
      ∃ e ∈ l, e.1 ≠ Knd.rej ∧ pt e = x
  | [], h => by simp at h
  | e :: l, h => by
    rcases e with ⟨k, y, d⟩
    simp only [List.filterMap_cons, fx] at h
    split_ifs at h with hk
    · obtain ⟨e, he, h1, h2⟩ := exists_of_lookup_fx h
      exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩
    · rw [List.lookup_cons] at h
      by_cases hxy : x = y
      · exact ⟨(k, y, d), List.mem_cons_self, hk, hxy.symm⟩
      · rw [beq_false_of_ne hxy] at h
        obtain ⟨e, he, h1, h2⟩ := exists_of_lookup_fx h
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

lemma mem_fq_of_mem_fp {y : PK × Salt × M} {l : List (Ent PK M Salt C)}
    (h : y ∈ l.filterMap fp) : y ∈ l.filterMap fq := by
  rw [List.mem_filterMap] at h ⊢
  obtain ⟨e, he, hfp⟩ := h
  refine ⟨e, he, ?_⟩
  unfold fp at hfp
  unfold fq
  split_ifs at hfp with hk
  · simp only [Option.some.injEq] at hfp
    simp [hk, hfp]

lemma mem_fp_of_mem_fq {y : PK × Salt × M} {l : List (Ent PK M Salt C)}
    (hn : (l.map pt).Nodup) (h : y ∈ l.filterMap fq)
    (hl : (List.lookup y (l.filterMap fx)).isSome) : y ∈ l.filterMap fp := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hl
  obtain ⟨e', he', hk', hpt'⟩ := exists_of_lookup_fx hc
  rw [List.mem_filterMap] at h ⊢
  obtain ⟨e, he, hfq⟩ := h
  unfold fq at hfq
  split_ifs at hfq with hk
  simp only [Option.some.injEq] at hfq
  have hee : e = e' := List.inj_on_of_nodup_map hn he he' (hfq.trans hpt'.symm)
  subst hee
  refine ⟨e, he, ?_⟩
  unfold fp
  rcases e with ⟨_ | _ | _, z, d⟩
  · exact absurd rfl hk
  · simpa using hfq
  · exact absurd rfl hk'

end C7

lemma hashW_tab (st : St PK M Salt C T) (x : PK × Salt × M) :
    ∀ z ∈ (hashW st x).support, z.2.1.ok = true → (List.lookup x z.2.1.tab).isSome := by
  intro z hz hok
  unfold hashW at hz
  split_ifs at hz with h
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [h] at hok
  · split at hz
    · rename_i c hc
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp [hc]
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨c, -, rfl⟩ := hz
      simp

/-- After the verification query, the forgery's RO point is in the table of `G₂` unless `G₂`
aborted. -/
lemma run_withVer_tab (L : ℕ) (pk : PK) (cs : PMF (C × V))
    (t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)) :
    ∀ x ∈ (run (S.implW mkE L pk cs) (withVer pk t) (St.init, [])).support,
      x.2.1.ok = true → (List.lookup (pk, x.1.1.2.1, x.1.1.1) x.2.1.tab).isSome := by
  intro x hx
  rw [withVer, run_bind, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, -, hx⟩ := hx
  rw [run_query, PMF.mem_support_bind_iff] at hx
  obtain ⟨z, hz, hx⟩ := hx
  simp only [run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  change z ∈ ((hashW y.2.1 (pk, y.1.2.1, y.1.1)).map
    fun u => (u.1, (u.2.1, u.2.2 ++ y.2.2))).support at hz
  rw [PMF.support_map] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  exact hashW_tab _ _ u hu

/-! ### Claim 7 -/

/-- The term of Claim 7, `((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / |Salt|` (`|Salt| = 2^k`). -/
def claim7Term (p : ℝ≥0∞) (Qs QH : ℕ) : ℝ≥0∞ :=
  (((Qs : ℝ≥0∞) + 1) / (2 * p ^ 2) + 2 * (QH : ℝ≥0∞) / p) * (Qs : ℝ≥0∞) /
    (Fintype.card Salt : ℝ≥0∞)

/-- **Claim 7** ([BBD+23, Thm. 3]: the steps "Sign" to "Prog" and "Prog" to "Trans"), proved in
`claim7_proof`. For every adversary with at most `Q_s` signing and `Q_H` RO queries and every cap
`L`: `|Pr[G₁ ⇒ 1] - Pr[G₂ ⇒ 1]| ≤ ((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / |Salt|`. In `G₁` the
signing oracle queries the RO in every repetition; in `G₂` it programs the RO only for the
accepted repetition, and aborts if that point was queried before. -/
def claim7 (p : ℝ≥0∞) (Qs QH : ℕ) : Prop :=
  ∀ (A : Adversary PK M Salt C T) (L : ℕ), (∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t) →
    absDiff ((Thm2.game1 S A L).toOuterMeasure {x | Thm2.Win1 S x})
      ((Thm2.game2 S A L).toOuterMeasure {x | S.EvB x}) ≤ claim7Term (Salt := Salt) p Qs QH

/-- **Claim 7 for one key and one choice of the adversary's coins.** -/
theorem claim7_run (L : ℕ) (k : SK × PK) {p : ℝ≥0∞} (hp1 : p ≤ 1)
    (hacc : p ≤ (S.csReal k.1 k.2).toOuterMeasure {cv | S.short cv.2 = true}) {Qs QH : ℕ}
    (t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T))
    (ht : Bounded Qry.isSign Qs QH t) :
    let P1 := run (S.impl true 0 L (S.preSmp k.1) k.2 (S.csReal k.1 k.2) hashLazy) (withVer k.2 t)
      St.init
    let P2 := run (S.implP false false 0 L k.2 (S.csReal k.1 k.2)) (withVer k.2 t) St.init
    P1.toOuterMeasure {x | Thm2.Win1 S (k.2, x)} ≤
        P2.toOuterMeasure {x | S.EvB (k.2, x)} + claim7Term (Salt := Salt) p Qs QH ∧
      P2.toOuterMeasure {x | S.EvB (k.2, x)} ≤
        P1.toOuterMeasure {x | Thm2.Win1 S (k.2, x)} + claim7Term (Salt := Salt) p Qs QH := by
  intro P1 P2
  set pk := k.2
  set cs := S.csReal k.1 k.2
  set J := S.implW mkE L pk cs
  set tr := withVer pk t
  set PJ := run J tr (St.init, [])
  have hb : Bounded Qry.isSign Qs (QH + 1) tr := bounded_withVer pk ht
  -- `G₂` is the logged game with the log forgotten
  have hproj : PJ.map (fun x => (x.1, x.2.1)) = P2 :=
    run_map_proj J _ Prod.fst (fun q sl => S.implW_proj mkE L pk cs q sl) tr (St.init, [])
  have h2 : ∀ E : ((M × Salt × T) × C) × St PK M Salt C T → Prop,
      P2.toOuterMeasure {x | E x} = PJ.toOuterMeasure {x | E (x.1, x.2.1)} := by
    intro E
    rw [← hproj, PMF.toOuterMeasure_map_apply]
    rfl
  -- the coupling with `G₁`
  have hdom : ∀ g : ((M × Salt × T) × C) × St PK M Salt C T → ℝ≥0∞,
      ∑' x, PJ x * (if (x.2.2.map pt).Nodup then g (x.1, stF x.2) else 0) ≤ ∑' y, P1 y * g y :=
    run_dom _ J stF (fun t => (t.2.map pt).Nodup) Inv
      (fun q t x hG hx => by
        have : x ∈ (J q t).support := (PMF.mem_support_iff _ _).2 hx
        simp only [J, implW, PMF.support_map, Set.mem_image] at this
        obtain ⟨y, -, rfl⟩ := this
        exact not_nodup_append _ hG)
      (fun q t x hI hx => S.implW_inv mkE_ok L pk cs q t hI x ((PMF.mem_support_iff _ _).2 hx))
      (fun q t hG hI g => S.stepE_dom L (S.preSmp k.1) pk cs q t hG hI g)
      tr (St.init, []) ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp [St.init] at h⟩
  have hInv : ∀ x ∈ PJ.support, Inv x.2 :=
    run_support_inv J Inv (fun q t hI x hx => S.implW_inv mkE_ok L pk cs q t hI x hx) tr
      (St.init, []) ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => by simp [St.init] at h⟩
  have htab := S.run_withVer_tab L pk cs t
  -- the probability that the log repeats a point
  set B := PJ.toOuterMeasure {x | ¬ (x.2.2.map pt).Nodup}
  have hB : B ≤ claim7Term (Salt := Salt) p Qs QH := by
    have h1 : B = ∑' x, run (S.implW mkL L pk cs) tr (St.init, []) x * Vd x.2.2 := by
      simp only [B, PJ, J, S.run_implW_fill L pk cs tr, PMF.toOuterMeasure_bind_apply,
        fillS, PMF.toOuterMeasure_map_apply]
      rfl
    rw [h1]
    refine (S.lazy_bound L pk cs hp1 hacc hb).trans ?_
    simp only [PsiW, Vd, fillL, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, List.map_nil,
      List.nodup_nil, not_true_eq_false, ↓reduceIte, zero_add, Phi, nT, nH, nR,
      List.countP_nil, claim7Term, κ]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (final_arith p hp1 Qs QH) zero_le
  -- the indicator sums
  have hsum : ∀ (E : ((M × Salt × T) × C) × St PK M Salt C T → Prop)
      (F : ((M × Salt × T) × C) × (St PK M Salt C T × List (Ent PK M Salt C)) → Prop),
      (∀ x ∈ PJ.support, (x.2.2.map pt).Nodup → F x → E (x.1, stF x.2)) →
      PJ.toOuterMeasure {x | F x ∧ (x.2.2.map pt).Nodup} ≤ P1.toOuterMeasure {y | E y} := by
    intro E F hEF
    classical
    calc PJ.toOuterMeasure {x | F x ∧ (x.2.2.map pt).Nodup}
        ≤ ∑' x, PJ x * (if (x.2.2.map pt).Nodup then
            (if E (x.1, stF x.2) then 1 else 0) else 0) := by
          rw [PMF.toOuterMeasure_apply]
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases hx : PJ x = 0
          · simp [Set.indicator, hx]
          by_cases hF : F x ∧ (x.2.2.map pt).Nodup
          · have := hEF x ((PMF.mem_support_iff _ _).2 hx) hF.2 hF.1
            simp [Set.indicator, hF, this]
          · simp [Set.indicator, hF]
      _ ≤ ∑' y, P1 y * (if E y then 1 else 0) := hdom fun y => if E y then 1 else 0
      _ = P1.toOuterMeasure {y | E y} := by
          rw [PMF.toOuterMeasure_apply]
          exact tsum_congr fun y => by simp [Set.indicator]
  constructor
  · -- `Pr[G₁] ≤ Pr_J[EvB ∨ bad] ≤ Pr[G₂] + Pr[bad]`
    have hc := hsum (fun y => ¬ Thm2.Win1 S (pk, y)) (fun x => ¬ S.EvB (pk, (x.1, x.2.1)))
      (fun x hx hn hE hW => hE ⟨hW.1, ?_, (hInv x hx).ok hn⟩)
    · have hW := PMF.toOuterMeasure_add_compl P1 {y | Thm2.Win1 S (pk, y)}
      have hJ := PMF.toOuterMeasure_add_compl PJ
        {x | S.EvB (pk, (x.1, x.2.1)) ∨ ¬ (x.2.2.map pt).Nodup}
      have hset : {x | S.EvB (pk, (x.1, x.2.1)) ∨ ¬ (x.2.2.map pt).Nodup}ᶜ =
          {x : ((M × Salt × T) × C) × (St PK M Salt C T × List (Ent PK M Salt C)) |
            ¬ S.EvB (pk, (x.1, x.2.1)) ∧ (x.2.2.map pt).Nodup} := by
        ext x; simp
      have hset' : {y | Thm2.Win1 S (pk, y)}ᶜ = {y | ¬ Thm2.Win1 S (pk, y)} := rfl
      rw [hset] at hJ
      rw [hset'] at hW
      have hle : P1.toOuterMeasure {y | Thm2.Win1 S (pk, y)} ≤
          PJ.toOuterMeasure {x | S.EvB (pk, (x.1, x.2.1)) ∨ ¬ (x.2.2.map pt).Nodup} := by
        have hne : P1.toOuterMeasure {y | ¬ Thm2.Win1 S (pk, y)} ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (toOuterMeasure_le_one _ _)
        refine (ENNReal.add_le_add_iff_right hne).1 ?_
        rw [hW, ← hJ]
        exact add_le_add le_rfl hc
      rw [h2 (fun y => S.EvB (pk, y))]
      exact hle.trans ((MeasureTheory.measure_union_le _ _).trans' (le_of_eq (by congr 1)) |>.trans
        (add_le_add le_rfl hB))
    · -- the forgery's point is a programmed point of `G₂`
      have hn' := hn
      obtain ⟨hcoll, htab2, hprog⟩ : x.2.1.coll = false ∧ x.2.1.tab = x.2.2.filterMap fx ∧
          x.2.1.prog = x.2.2.filterMap fp := by
        have h := hInv x hx
        have hc : x.2.1.coll = false := by
          cases hc : x.2.1.coll
          · rfl
          · exact absurd hn (h.2.2 hc)
        exact ⟨hc, (h.2.1 hc).1, (h.2.1 hc).2⟩
      have hl := htab x hx ((hInv x hx).ok hn)
      rw [htab2] at hl
      have hp := hW.2
      simp only [fpt, stF] at hp
      rw [hprog]
      exact mem_fp_of_mem_fq hn hp hl
  · -- `Pr[G₂] = Pr_J[EvB] ≤ Pr[G₁] + Pr[bad]`
    rw [h2 (fun y => S.EvB (pk, y))]
    have hc := hsum (fun y => Thm2.Win1 S (pk, y)) (fun x => S.EvB (pk, (x.1, x.2.1)))
      (fun x hx hn hE => by
        refine ⟨hE.1, ?_⟩
        have h := hInv x hx
        have hc : x.2.1.coll = false := by
          cases hc : x.2.1.coll
          · rfl
          · exact absurd hn (h.2.2 hc)
        have hp := hE.2.1
        rw [(h.2.1 hc).2] at hp
        exact mem_fq_of_mem_fp hp)
    calc PJ.toOuterMeasure {x | S.EvB (pk, (x.1, x.2.1))}
        ≤ PJ.toOuterMeasure ({x | S.EvB (pk, (x.1, x.2.1)) ∧ (x.2.2.map pt).Nodup} ∪
            {x | ¬ (x.2.2.map pt).Nodup}) := MeasureTheory.measure_mono fun x hx => by
          by_cases hn : (x.2.2.map pt).Nodup
          · exact Or.inl ⟨hx, hn⟩
          · exact Or.inr hn
      _ ≤ _ := (MeasureTheory.measure_union_le _ _).trans (add_le_add hc hB)

/-- **Claim 7** ([BBD+23, Thm. 3]), proved for the Lean games `Thm2.game1` and `Thm2.game2`:
for every adversary with at most `Q_s` signing and `Q_H` RO queries and every cap `L`,
`|Pr[G₁ ⇒ 1] - Pr[G₂ ⇒ 1]| ≤ ((Q_s + 1)/(2p²) + 2Q_H/p) · Q_s / |Salt|` with
`p = p_PreSmp,β`. No further hypothesis is needed: for `p = 0` and `Q_s ≥ 1` the bound is `⊤`. -/
theorem claim7_proof (Qs QH : ℕ) : S.claim7 S.pPreSmp Qs QH := by
  intro A L hA
  have hp1 := S.pPreSmp_le_one
  rw [absDiff_le_iff, Thm2.game1, ufcma, game_prob, Thm2.game2, gameP_prob]
  exact ⟨tsum_tsum_le_add _ _ _ _ _ fun k hk t ht =>
      (S.claim7_run L k hp1 (S.csReal_short_ge k.1 k.2 (S.pPreSmp_le k hk)) t (hA k.2 t ht)).1,
    tsum_tsum_le_add _ _ _ _ _ fun k hk t ht =>
      (S.claim7_run L k hp1 (S.csReal_short_ge k.1 k.2 (S.pPreSmp_le k hk)) t (hA k.2 t ht)).2⟩

end Scheme

end Falcon
