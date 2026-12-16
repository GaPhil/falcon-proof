import FalconProof.Falcon.Tuple

/-!
# Claim 5 (`G₄ = G₅`) and the lazy-sampling lemma for the reduction (Claim 6)

* `condFib G g c`: the law of `v ← G` conditioned on `g v = c`. For `G = D_{R,s}²` and
  `g = f_h` this is `D_{Λ(B)_{(c,0)}, s}`, the Gaussian over the coset (both are proportional
  to `ρ_s` on the coset).
* `pjoint_condFib` (used for Claim 5, `claim5`): first `c ← f_h(D_{R,s})` and then `s ← D_{Λ_c}` is the same as
  `s ← D_{R,s}` and `c := f_h(s)`. Hence `G₄` and `G₅` are the same game.
* **Lazy sampling vs. given targets** (`tape_run_eq`): answering fresh RO queries with fresh
  uniform values is the same as answering them from a list of `n` i.i.d. uniform targets,
  provided at most `n` fresh queries are made. This is what lets the R-ISIS adversary embed
  its targets.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-! ### Conditioning on a fibre -/

variable {V C : Type}

open Classical in

/-- The law of `v ← G` conditioned on `g v = c` (arbitrary if this has probability `0`). -/
def condFib (G : PMF V) (g : V → C) (c : C) : PMF V :=
  if h : (G.map g) c = 0 then G else
    PMF.normalize (fun v => if c = g v then G v else 0)
      (by rwa [← PMF.map_apply])
      (by rw [← PMF.map_apply]; exact PMF.apply_ne_top _ _)

open Classical in
/-- Sampling `c ← g(G)` and then `v ← G` conditioned on `g v = c` is sampling `v ← G` and
setting `c = g v`: `pjoint (g(G)) (condFib G g) = (v ↦ (g v, v))(G)`. -/
theorem pjoint_condFib (G : PMF V) (g : V → C) :
    pjoint (G.map g) (condFib G g) = G.map fun v => (g v, v) := by
  classical
  ext ⟨c, v⟩
  have hR : (G.map fun v => (g v, v)) (c, v) = if c = g v then G v else 0 := by
    rw [PMF.map_apply, tsum_eq_single v]
    · by_cases hc : c = g v <;> simp [hc]
    · intro w hw
      rw [if_neg]
      intro h
      simp only [Prod.mk.injEq] at h
      exact hw h.2.symm
  rw [pjoint_apply, hR]
  by_cases hm : (G.map g) c = 0
  · rw [hm, zero_mul]
    split_ifs with hc
    · have : G v ≤ (G.map g) c := by
        rw [PMF.map_apply]
        exact ENNReal.le_tsum v |>.trans_eq' (by simp [hc])
      rw [hm] at this
      exact (le_antisymm this zero_le).symm
    · rfl
  · rw [condFib, dif_neg hm, PMF.normalize_apply, ← PMF.map_apply]
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel hm (PMF.apply_ne_top _ _), mul_one]

/-! ### Uniform lists of targets -/

variable [Fintype C] [Nonempty C]

/-- `n` i.i.d. uniform elements of `C`, as a list. -/
def listUniform (C : Type) [Fintype C] [Nonempty C] : ℕ → PMF (List C)
  | 0 => PMF.pure []
  | n + 1 => (PMF.uniformOfFintype C).bind fun c => (listUniform C n).map (c :: ·)

lemma listUniform_succ_bind {γ : Type} (n : ℕ) (F : List C → PMF γ) :
    (listUniform C (n + 1)).bind F =
      (PMF.uniformOfFintype C).bind fun c => (listUniform C n).bind fun τ => F (c :: τ) := by
  simp only [listUniform, PMF.bind_bind, PMF.bind_map]
  rfl

lemma length_of_mem_listUniform {n : ℕ} {τ : List C} (h : τ ∈ (listUniform C n).support) :
    τ.length = n := by
  induction n generalizing τ with
  | zero => simpa [listUniform] using h
  | succ n ih =>
    simp only [listUniform, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
    obtain ⟨c, -, τ', hτ', rfl⟩ := h
    simp [ih hτ']

/-! ### Oracle implementations with a target tape -/

variable {SK PK M Salt T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Inhabited Salt] [Inhabited C] [Inhabited T]

open St

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- The random oracle answering fresh queries from a list of targets. -/
def hashTape (st : St PK M Salt C T) (τ : List C) (x : PK × Salt × M) :
    PMF (C × (St PK M Salt C T × List C)) :=
  if st.ok = false then PMF.pure (default, (st, τ)) else
  match List.lookup x st.tab with
  | some c => PMF.pure (c, (st, τ))
  | none => match τ with
    | [] => PMF.pure (default, (st, τ))
    | c :: τ' => PMF.pure (c, ({ st with tab := (x, c) :: st.tab, nh := st.nh + 1 }, τ'))

/-- `G₅`'s oracles with the RO's fresh answers taken from a target tape. -/
def implTape (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List C) := fun q sτ =>
  match q with
  | .sign m => (S.signImpl false Cs L pre pk cs sτ.1 m).map fun x => (x.1, (x.2, sτ.2))
  | .hash x => hashTape sτ.1 sτ.2 x

omit [Inhabited C] [Inhabited T] [Fintype Salt] [Nonempty Salt] [Inhabited Salt] in
lemma hashLazy_of_some {st : St PK M Salt C T} {x : PK × Salt × M} {c : C}
    (h : List.lookup x st.tab = some c) : hashLazy st x = PMF.pure (c, st) := by
  simp [hashLazy, h]

omit [Inhabited C] [Inhabited T] [Fintype Salt] [Nonempty Salt] [Inhabited Salt] in
lemma hashLazy_of_none {st : St PK M Salt C T} {x : PK × Salt × M}
    (h : List.lookup x st.tab = none) : hashLazy st x = (PMF.uniformOfFintype C).map fun c =>
      (c, { st with tab := (x, c) :: st.tab, nh := st.nh + 1 }) := by
  simp [hashLazy, h]

/-- **Lazy sampling = given targets.** For a tree with at most `qh` hash queries and a tape of
`n ≥ qh` i.i.d. uniform targets, running with the tape (and forgetting it) is the same as
running with the lazily sampled random oracle. -/
theorem tape_run_eq (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) {α : Type} :
    ∀ {qs qh : ℕ} {t : OC (Qry PK M Salt) (Ans PK M Salt C T) α},
      OC.Bounded Qry.isSign qs qh t → ∀ (st : St PK M Salt C T) (n : ℕ), qh ≤ n →
        (listUniform C n).bind (fun τ =>
          (run (S.implTape Cs L pre pk cs) t (st, τ)).map fun x => (x.1, x.2.1)) =
        run (S.impl false Cs L pre pk cs hashLazy) t st := by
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
      simp only [run_query, implTape, PMF.bind_map, PMF.map_bind]
      change (listUniform C n).bind (fun τ =>
          (S.signImpl false Cs L pre pk cs st m).bind fun y =>
            (run (S.implTape Cs L pre pk cs) (k y.1) (y.2, τ)).map fun x => (x.1, x.2.1)) =
        (S.signImpl false Cs L pre pk cs st m).bind fun y =>
          run (S.impl false Cs L pre pk cs hashLazy) (k y.1) y.2
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun y => ?_)
      exact ih y.1 y.2 n hn
  | @queryB qs qh q k hq _ ih =>
    intro st n hn
    cases q with
    | sign m => simp [Qry.isSign] at hq
    | hash x =>
      simp only [run_query]
      change (listUniform C n).bind (fun τ =>
          ((hashTape st τ x).bind fun y => run (S.implTape Cs L pre pk cs) (k y.1) y.2).map
            fun x => (x.1, x.2.1)) =
        (hashImpl false hashLazy st x).bind fun y =>
          run (S.impl false Cs L pre pk cs hashLazy) (k y.1) y.2
      by_cases hst : st.ok = false
      · simp only [hashTape, hashImpl, hst, ↓reduceIte, and_self, PMF.pure_bind]
        exact ih default st n (by omega)
      · have hst' : st.ok = true := by simpa using hst
        rcases hlook : List.lookup x st.tab with _ | c
        · -- fresh point: consume the head of the tape
          obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [listUniform_succ_bind]
          simp only [hashTape, hashImpl, hst', hlook, Bool.true_eq_false, and_false, ↓reduceIte,
            PMF.pure_bind]
          rw [hashLazy_of_none hlook, PMF.bind_map]
          refine congrArg _ (funext fun c => ?_)
          exact ih c _ n (by omega)
        · simp only [hashTape, hashImpl, hst', hlook, Bool.true_eq_false, and_false, ↓reduceIte,
            PMF.pure_bind]
          rw [hashLazy_of_some hlook, PMF.pure_bind]
          exact ih c st n (by omega)
  | mono _ hs hh ih =>
    intro st n hn
    exact ih st n (hh.trans hn)

end Scheme

end Falcon
