import FalconProof.Falcon.BadEvents

/-!
# Claims 3 and 4: the pre-sampled tuple

The games `G₂`, `G₃`, `G₄` differ only in how a signing repetition on a fresh RO point obtains
`(c, s)`. In each of them this pair is `w ← D_k` followed by `(c, s) ← use_k(w)` for a key
`k = (B, h)`, a distribution `D_k` and a randomised function `use_k` that is the same in the two
games of a hop:

* Claim 3 (`G₂ → G₃`): `w = c`, `D_k = U(R_q)` or `Q_h`, and `use_k(c)` samples
  `s ← PreSmp(B, s, (c, 0))`;
* Claim 4 (`G₃ → G₄`): `w = (c, s)`, `D_k` is `G₃`'s or `G₄`'s sampler, and `use_k` is the
  identity.

Because of the budget at most `C_s` repetitions sample a fresh point. As in the paper, the game
is a randomised function of the `(C_s + 1)`-tuple `((B, h), w₁, …, w_{C_s})` (`game_eq_tupLaw`),
where the `i`-th repetition on a fresh point uses `wᵢ` (`implT`, `run_tape_eq`). Then:

* data processing (Lemma 15, through `lemma15_kernel`): `R_a(G_i ‖ G_j) ≤ R_a(P̄ ‖ Q̄)`;
* Rényi divergence for dependent random variables (Lemma 16, `lemma16`) with
  `r_{a,0} = 1` (the key has the same distribution in `P̄` and `Q̄`) and
  `r_{a,i} = max_{(·, h) ∈ TpdGen} R_a(D_k ‖ D'_k)` for `i ≥ 1` (`prenyi_tupleLaw_bind_le`);
* probability preservation (Lemma 14, `lemma14`, in `game_prob_hop`).

`tuple_hop` combines the three steps; it gives Claim 3, and `pair_hop`, for tuples of pairs
`(c, s)`, gives Claim 4 of Theorem 1 and Claim 9 of Theorem 2 (`claim3`, `claim4` in
`Theorem1.lean`, `claim9` in `ProgHops.lean`).
-/

open scoped ENNReal

noncomputable section

namespace Falcon

lemma bind_congr_support {β γ : Type} (P : PMF β) (f g : β → PMF γ)
    (h : ∀ x ∈ P.support, f x = g x) : P.bind f = P.bind g := by
  ext y
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : P x = 0
  · simp [hx]
  · rw [h x ((PMF.mem_support_iff _ _).2 hx)]

/-! ### I.i.d. lists -/

section List

variable {X : Type}

/-- `n` i.i.d. samples from `D`. -/
def listIID (D : PMF X) : ℕ → PMF (List X)
  | 0 => PMF.pure []
  | n + 1 => D.bind fun x => (listIID D n).map (x :: ·)

lemma listIID_succ_bind {γ : Type} (D : PMF X) (n : ℕ) (F : List X → PMF γ) :
    (listIID D (n + 1)).bind F = D.bind fun x => (listIID D n).bind fun τ => F (x :: τ) := by
  simp only [listIID, PMF.bind_bind, PMF.bind_map]
  rfl

/-- Appending one more independent sample at the end gives `n + 1` i.i.d. samples. -/
lemma listIID_snoc (D : PMF X) :
    ∀ n, (listIID D n).bind (fun τ => D.map fun x => τ ++ [x]) = listIID D (n + 1)
  | 0 => by
    simp only [listIID, PMF.pure_bind, List.nil_append]
    rw [← PMF.bind_pure_comp]
    simp only [Function.comp_def, PMF.pure_map]
  | n + 1 => by
    rw [listIID_succ_bind]
    conv_rhs => rw [listIID]
    refine congrArg _ (funext fun x => ?_)
    rw [← listIID_snoc D n, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, List.cons_append]

lemma length_of_mem_listIID {D : PMF X} {n : ℕ} {τ : List X} (h : τ ∈ (listIID D n).support) :
    τ.length = n := by
  induction n generalizing τ with
  | zero => simpa [listIID] using h
  | succ n ih =>
    simp only [listIID, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at h
    obtain ⟨c, -, τ', hτ', rfl⟩ := h
    simp [ih hτ']

end List

/-! ### Rényi power sums -/

/-- `R_a(P ‖ Q)^{a-1} ≥ 1`. -/
lemma one_le_rsum {β : Type} {a : ℝ} (ha : 1 < a) (P Q : PMF β) : 1 ≤ rsum a P Q := by
  by_cases h : rsum a P Q = ⊤
  · rw [h]; exact le_top
  have h1 : ∀ R : PMF β, R.toOuterMeasure Set.univ = 1 := fun R => by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
  have := prob_rpow_le_rsum ha (PAbsCont.of_rsum_ne_top ha h) Set.univ
  rwa [h1, h1, ENNReal.one_rpow, ENNReal.one_rpow, mul_one] at this

/-- `R_a(P ‖ Q)^{a-1}` is the power sum. -/
lemma rsum_eq_prenyi_rpow {β : Type} {a : ℝ} (ha : 1 < a) (P Q : PMF β) :
    rsum a P Q = prenyi a P Q ^ (a - 1) := by
  rw [prenyi, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by linarith : a - 1 ≠ 0),
    ENNReal.rpow_one]

/-- `R_a(P ‖ P) = 1`. -/
lemma prenyi_same {β : Type} {a : ℝ} (ha : 1 < a) (P : PMF β) : prenyi a P P = 1 := by
  rw [prenyi, rsum_same ha, ENNReal.one_rpow]

/-- **Lemma 15 for a randomised function `Φ`**, in terms of `R_a`:
`R_a(P^Φ ‖ Q^Φ) ≤ R_a(P ‖ Q)` (from `lemma15_kernel`). -/
lemma prenyi_bind_le {β γ : Type} {a : ℝ} (ha : 1 < a) (P Q : PMF β) (Φ : β → PMF γ) :
    prenyi a (P.bind Φ) (Q.bind Φ) ≤ prenyi a P Q :=
  ENNReal.rpow_le_rpow (lemma15_kernel ha P Q Φ) (one_div_nonneg.2 (by linarith))

/-- `R_a(P ‖ Q) ≥ 1`. -/
lemma one_le_prenyi {β : Type} {a : ℝ} (ha : 1 < a) (P Q : PMF β) : 1 ≤ prenyi a P Q := by
  have := ENNReal.rpow_le_rpow (one_le_rsum ha P Q)
    (one_div_nonneg.2 (by linarith : (0 : ℝ) ≤ a - 1))
  rwa [ENNReal.one_rpow] at this

/-- **The probability step of every Rényi hop (Lemma 14).** If `R_a(P ‖ Q) ≤ R < ∞`, then
`P(E) ≤ (R · Q(E))^{(a-1)/a}`, which is `Q(E) ≥ P(E)^{a/(a-1)} / R_a(P ‖ Q)` (`lemma14`) for
the event `E ∩ sup(Q)`, which has the same probability as `E` under `Q` and under `P`. -/
theorem game_prob_hop {β : Type} {a : ℝ} (ha : 1 < a) (P Q : PMF β) {R : ℝ≥0∞} (hR' : R ≠ ⊤)
    (hR : prenyi a P Q ≤ R) (E : Set β) :
    P.toOuterMeasure E ≤ (R * Q.toOuterMeasure E) ^ ((a - 1) / a) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  have hD : prenyi a P Q ≠ ⊤ := ne_top_of_le_ne_top hR' hR
  have hac : PAbsCont P Q := PAbsCont.of_rsum_ne_top ha (by
    rw [rsum_eq_prenyi_rpow ha]; exact ENNReal.rpow_ne_top_of_nonneg ha1.le hD)
  -- Lemma 14 for the event `E ∩ sup(Q)`
  have h14 := (lemma14 ha hac (E ∩ Q.support) Set.inter_subset_right).1
  have hQ : Q.toOuterMeasure (E ∩ Q.support) = Q.toOuterMeasure E :=
    PMF.toOuterMeasure_apply_inter_support Q E
  have hP : P.toOuterMeasure (E ∩ Q.support) = P.toOuterMeasure E := by
    refine le_antisymm (P.toOuterMeasure.mono Set.inter_subset_left) ?_
    rw [← PMF.toOuterMeasure_apply_inter_support P E]
    refine P.toOuterMeasure.mono (Set.inter_subset_inter_right _ fun x hx => ?_)
    rw [PMF.mem_support_iff] at hx ⊢
    exact fun h0 => hx (hac x h0)
  rw [hQ, hP, ENNReal.div_le_iff (zero_lt_one.trans_le (one_le_prenyi ha P Q)).ne' hD] at h14
  have hexp : a / (a - 1) * ((a - 1) / a) = 1 := by field_simp
  calc P.toOuterMeasure E = (P.toOuterMeasure E ^ (a / (a - 1))) ^ ((a - 1) / a) := by
        rw [← ENNReal.rpow_mul, hexp, ENNReal.rpow_one]
    _ ≤ (Q.toOuterMeasure E * prenyi a P Q) ^ ((a - 1) / a) :=
        ENNReal.rpow_le_rpow h14 (div_nonneg ha1.le ha0.le)
    _ ≤ (R * Q.toOuterMeasure E) ^ ((a - 1) / a) := by
        refine ENNReal.rpow_le_rpow ?_ (div_nonneg ha1.le ha0.le)
        rw [mul_comm]
        exact mul_le_mul_left hR _


/-! ### The tuple `((B, h), w₁, …, w_Q)` -/

section KeyTuple

variable {K W : Type}

/-- The variable types of the tuple `(X_0, X_1, …) = (k, w₁, w₂, …)`. -/
def KeyTup (K W : Type) : ℕ → Type
  | 0 => K
  | _ + 1 => W

/-- The key `X_0` of a nonempty prefix. -/
def tupKey : (n : ℕ) → PreTuple (KeyTup K W) (n + 1) → K
  | 0, x => x.2
  | n + 1, x => tupKey n x.1

/-- The variables `(X_1, …, X_n)` of a prefix of length `n + 1`, as a list. -/
def tupList : (n : ℕ) → PreTuple (KeyTup K W) (n + 1) → List W
  | 0, _ => []
  | n + 1, x => tupList n x.1 ++ [show W from x.2]

/-- Conditionals of the tuple: `X_0 ← G`, and `X_i ← D(X_0)` for `i ≥ 1`, independently of
`X_1, …, X_{i-1}`. -/
def keyCond (G : PMF K) (D : K → PMF W) : (i : ℕ) → PreTuple (KeyTup K W) i → PMF (KeyTup K W i)
  | 0, _ => G
  | i + 1, x => D (tupKey i x)

/-- The tuple is `k ← G` followed by `n` i.i.d. samples from `D(k)`. -/
theorem tupLaw_keyCond (G : PMF K) (D : K → PMF W) :
    ∀ n, (tupleLaw (keyCond G D) (n + 1)).map (fun x => (tupKey n x, tupList n x)) =
      G.bind fun k => (listIID (D k) n).map fun τ => (k, τ)
  | 0 => by
    change (pjoint (PMF.pure ()) (fun _ => G)).map (fun x : Unit × K => (x.2, ([] : List W))) =
      G.bind fun k => (PMF.pure []).map fun τ => (k, τ)
    simp only [pjoint, PMF.pure_bind, PMF.map_comp, PMF.pure_map, Function.comp_def]
    rw [← PMF.bind_pure_comp]
    rfl
  | n + 1 => by
    have hn := tupLaw_keyCond G D n
    calc (tupleLaw (keyCond G D) (n + 2)).map (fun x => (tupKey (n + 1) x, tupList (n + 1) x))
        = (pjoint (tupleLaw (keyCond G D) (n + 1)) (fun x => D (tupKey n x))).map
            (fun x => (tupKey n x.1, tupList n x.1 ++ [x.2])) := rfl
      _ = ((tupleLaw (keyCond G D) (n + 1)).map fun x => (tupKey n x, tupList n x)).bind
            fun kτ => (D kτ.1).map fun w => (kτ.1, kτ.2 ++ [w]) := by
          simp only [pjoint, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
      _ = G.bind fun k => (listIID (D k) (n + 1)).map fun τ => (k, τ) := by
          rw [hn, PMF.bind_bind]
          refine congrArg _ (funext fun k => ?_)
          rw [PMF.bind_map, ← listIID_snoc, PMF.map_bind]
          simp only [Function.comp_def, PMF.map_comp]

/-- A prefix in the support of the tuple has its key in the support of `G`. -/
lemma tupKey_mem (G : PMF K) (D : K → PMF W) :
    ∀ (n : ℕ) (x : PreTuple (KeyTup K W) (n + 1)), tupleLaw (keyCond G D) (n + 1) x ≠ 0 →
      G (tupKey n x) ≠ 0
  | 0, x, hx => by
    have h : tupleLaw (keyCond G D) 1 x = tupleLaw (keyCond G D) 0 x.1 * G x.2 :=
      pjoint_apply _ _ x.1 x.2
    rw [h] at hx
    exact right_ne_zero_of_mul hx
  | n + 1, x, hx => by
    have h : tupleLaw (keyCond G D) (n + 2) x =
        tupleLaw (keyCond G D) (n + 1) x.1 * D (tupKey n x.1) x.2 :=
      pjoint_apply _ _ x.1 x.2
    rw [h] at hx
    exact tupKey_mem G D n x.1 (left_ne_zero_of_mul hx)

/-- The pair `(X_0, X_1)` of a tuple of length 2 is `k ← G`, `w ← D(k)`. -/
lemma tupLaw_keyCond_two (G : PMF K) (D : K → PMF W) :
    (tupleLaw (keyCond G D) 2).map (fun x => (tupKey 0 x.1, x.2)) = pjoint G D := by
  change (pjoint (pjoint (PMF.pure ()) (fun _ => G)) (fun x : Unit × K => D x.2)).map
    (fun x : (Unit × K) × W => (x.1.2, x.2)) = pjoint G D
  simp only [pjoint, PMF.pure_bind, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]

/-- **The conditional divergence of a pair `(c, s)` (Claims 4 and 9).** For the pair
`(X_0, X_1) = (c, s)` with `c ← G` in both distributions and `s ← P(c)` or `s ← Q(c)`:
if `R_a(P(c) ‖ Q(c)) ≤ R` for every `c` in the support of `G`, and `R ≥ 1`, then
`R_a((c, s) ‖ (c, s')) ≤ R`. This is Lemma 16 for the 2-tuple `(c, s)`, with `r_{a,0} = 1` and
`r_{a,1} = R`. -/
theorem prenyi_pjoint_le {a : ℝ} (ha : 1 < a) (G : PMF K) (P Q : K → PMF W) {R : ℝ≥0∞}
    (hR : 1 ≤ R) (h : ∀ c, G c ≠ 0 → prenyi a (P c) (Q c) ≤ R) :
    prenyi a (pjoint G P) (pjoint G Q) ≤ R := by
  rw [← tupLaw_keyCond_two G P, ← tupLaw_keyCond_two G Q]
  -- Lemma 15
  refine (lemma15 ha _ _ _).trans ?_
  -- Lemma 16
  refine (lemma16 ha _ _ (fun i => if i = 0 then 1 else R) 2
    (fun i _ => by split_ifs <;> simp [hR]) ?_).trans ?_
  · intro i hi x hx
    match i, hi, x, hx with
    | 0, _, x, _ =>
      change prenyi a G G ≤ _
      simp [prenyi_same ha]
    | 1, _, x, hx =>
      change prenyi a (P (tupKey 0 x)) (Q (tupKey 0 x)) ≤ _
      simpa using h _ (tupKey_mem G P 0 x (by
        have h1 : tupleLaw (keyCond G P) 1 x = tupleLaw (keyCond G Q) 1 x := rfl
        rwa [h1]))
  · simp [Finset.prod_range_succ]

/-- **The Rényi step of Claims 3, 4 and 9.** Let two games be the same randomised function `Φ`
of the tuple `((B, h), w₁, …, w_n)` with `(B, h) ← TpdGen` in both, and `wᵢ ← D₁(B, h)` or
`wᵢ ← D₂(B, h)` independently given the key. If `R_a(D₁(k) ‖ D₂(k)) ≤ R` for every key `k` in
the support of `TpdGen`, then `R_a(G₁ ‖ G₂) ≤ R^n`: data processing (Lemma 15) bounds the
divergence of the games by that of the tuples, and Lemma 16 with `r_{a,0} = 1` and
`r_{a,i} = R` bounds it by `R^n`. -/
theorem prenyi_tupleLaw_bind_le {Out : Type} {a : ℝ} (ha : 1 < a) (G : PMF K)
    (D₁ D₂ : K → PMF W) {R : ℝ≥0∞} (hR : 1 ≤ R)
    (hD : ∀ k, G k ≠ 0 → prenyi a (D₁ k) (D₂ k) ≤ R) (n : ℕ) (Φ : K → List W → PMF Out) :
    prenyi a ((tupleLaw (keyCond G D₁) (n + 1)).bind fun x => Φ (tupKey n x) (tupList n x))
      ((tupleLaw (keyCond G D₂) (n + 1)).bind fun x => Φ (tupKey n x) (tupList n x)) ≤
      R ^ n := by
  -- Lemma 15
  refine (prenyi_bind_le ha _ _ _).trans ?_
  -- Lemma 16
  refine (lemma16 ha _ _ (fun i => if i = 0 then 1 else R) (n + 1)
    (fun i _ => by split_ifs <;> simp [hR]) ?_).trans ?_
  · intro i _ x hx
    cases i with
    | zero =>
      change prenyi a G G ≤ _
      simp [prenyi_same ha]
    | succ i =>
      simp only [keyCond, Nat.add_one_ne_zero, ↓reduceIte]
      exact hD _ (tupKey_mem G D₂ i x hx)
  · rw [Finset.prod_range_succ']
    simp

/-- **The Rényi hop on the tuple (Claims 3, 4 and 9).** For two games as in
`prenyi_tupleLaw_bind_le` with `R_a(D₁(k) ‖ D₂(k)) ≤ R < ∞` for every key `k` in the support of
`TpdGen`: `Pr[G₁ ∈ E] ≤ (R^n · Pr[G₂ ∈ E])^{(a-1)/a}`, by `prenyi_tupleLaw_bind_le` and
probability preservation (Lemma 14, `game_prob_hop`). -/
theorem tuple_hop {Out : Type} {a : ℝ} (ha : 1 < a) (G : PMF K) (D₁ D₂ : K → PMF W)
    {R : ℝ≥0∞} (hR : R ≠ ⊤) (hD : ∀ k, G k ≠ 0 → prenyi a (D₁ k) (D₂ k) ≤ R) (n : ℕ)
    (Φ : K → List W → PMF Out) (E : Set Out) :
    ((tupleLaw (keyCond G D₁) (n + 1)).bind fun x => Φ (tupKey n x) (tupList n x)).toOuterMeasure
        E ≤
      (R ^ n * ((tupleLaw (keyCond G D₂) (n + 1)).bind fun x =>
        Φ (tupKey n x) (tupList n x)).toOuterMeasure E) ^ ((a - 1) / a) := by
  have hR1 : 1 ≤ R := by
    obtain ⟨k, hk⟩ := G.support_nonempty
    exact (one_le_prenyi ha _ _).trans (hD k ((PMF.mem_support_iff _ _).1 hk))
  exact game_prob_hop ha _ _ (ENNReal.pow_ne_top hR)
    (prenyi_tupleLaw_bind_le ha G D₁ D₂ hR1 hD n Φ) E

/-- **The Rényi hop on the tuple of pairs, common to Claims 4 and 9.** The tuple entries are
pairs `wᵢ = (cᵢ, sᵢ)` with `cᵢ ← H(k)` in both games and `sᵢ ← P(k, cᵢ)` or `sᵢ ← Q(k, cᵢ)`.
If `R_a(P(k, c) ‖ Q(k, c)) ≤ R < ∞` for every key `k` in the support of `TpdGen` and every `c`,
then `Pr[G₁ ∈ E] ≤ (R^n · Pr[G₂ ∈ E])^{(a-1)/a}`: Lemma 16 for each pair (`prenyi_pjoint_le`)
and `tuple_hop`. -/
theorem pair_hop {C' V' Out : Type} {a : ℝ} (ha : 1 < a) (G : PMF K) (H : K → PMF C')
    (P Q : K → C' → PMF V') {R : ℝ≥0∞} (hR : R ≠ ⊤)
    (hD : ∀ k, G k ≠ 0 → ∀ c, prenyi a (P k c) (Q k c) ≤ R) (n : ℕ)
    (Φ : K → List (C' × V') → PMF Out) (E : Set Out) :
    ((tupleLaw (keyCond G fun k => pjoint (H k) (P k)) (n + 1)).bind fun x =>
        Φ (tupKey n x) (tupList n x)).toOuterMeasure E ≤
      (R ^ n * ((tupleLaw (keyCond G fun k => pjoint (H k) (Q k)) (n + 1)).bind fun x =>
        Φ (tupKey n x) (tupList n x)).toOuterMeasure E) ^ ((a - 1) / a) := by
  refine tuple_hop ha G _ _ hR (fun k hk => ?_) n Φ E
  have hR1 : 1 ≤ R := by
    obtain ⟨c, -⟩ := (H k).support_nonempty
    exact (one_le_prenyi ha _ _).trans (hD k hk c)
  exact prenyi_pjoint_le ha (H k) (P k) (Q k) hR1 fun c _ => hD k hk c

end KeyTuple

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### Dead-mode games reading `w₁, …, w_Q` from the tuple -/

section Tape

variable {W : Type} (Cs : ℕ) (pk : PK) (use : W → PMF (C × V))

/-- A dead-mode repetition that takes `w` from the head of the tuple on a fresh point and
obtains `(c, s) ← use(w)`. -/
def trialT (m : M) (sτ : St PK M Salt C T × List W) :
    PMF (Option (Salt × T) × (St PK M Salt C T × List W)) :=
  if Cs ≤ sτ.1.cnt then PMF.pure (none, ({ sτ.1 with ovr := true }, sτ.2))
  else (PMF.uniformOfFintype Salt).bind fun r =>
    match List.lookup (pk, r, m) sτ.1.tab with
    | some _ => PMF.pure (none, ({ sτ.1 with coll := true }, sτ.2))
    | none =>
      match sτ.2 with
      | [] => PMF.pure (none, ({ sτ.1 with ovr := true }, []))
      | w :: τ => (use w).map fun cv =>
          ((S.trialOut pk m sτ.1 r cv).1, ((S.trialOut pk m sτ.1 r cv).2, τ))

/-- The dead-mode signing loop reading from the tuple. -/
def loopT (m : M) : ℕ → St PK M Salt C T × List W →
    PMF ((Salt × T) × (St PK M Salt C T × List W))
  | 0, sτ => PMF.pure (default, (sτ.1.addSig m default, sτ.2))
  | ℓ + 1, sτ => (S.trialT Cs pk use m sτ).bind fun y =>
      if y.2.1.ok = false then PMF.pure (default, y.2)
      else match y.1 with
        | some σ => PMF.pure (σ, (y.2.1.addSig m σ, y.2.2))
        | none => loopT m ℓ y.2

/-- Oracles of `G₂`–`G₄` reading the fresh-point samples from the tuple. -/
def implT (L : ℕ) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T × List W) := fun q sτ =>
  match q with
  | .sign m => if sτ.1.ok = false then PMF.pure (default, sτ) else S.loopT Cs pk use m L sτ
  | .hash x => (hashImpl false (hashLazy (C := C)) sτ.1 x).map fun y => (y.1, (y.2, sτ.2))

end Tape

section Tape

variable {W : Type} (Cs : ℕ) (pk : PK) (pre : C → PMF V) (D : PMF W) (use : W → PMF (C × V))

omit [Inhabited Salt] [Inhabited C] [Inhabited T] in
/-- One repetition with a tuple of `n + 1` samples: a fresh point uses the first sample, the rest
of the tuple stays i.i.d. -/
lemma trialT_joint (m : M) (st : St PK M Salt C T) (n : ℕ) (hC : ¬ Cs ≤ st.cnt) {γ : Type}
    (G : Option (Salt × T) × (St PK M Salt C T × List W) → PMF γ) :
    (listIID D (n + 1)).bind (fun τ => (S.trialT Cs pk use m (st, τ)).bind G) =
      (S.trial false Cs pre pk (D.bind use) m st).bind fun y =>
        (listIID D (n + 1 - (y.2.cnt - st.cnt))).bind fun τ => G (y.1, (y.2, τ)) := by
  simp only [trialT, trial, hC, Bool.false_eq_true, ↓reduceIte, trialCore, PMF.bind_bind]
  rw [listIID_succ_bind]
  conv_lhs => arg 2; ext x; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => ?_)
  cases h : List.lookup (pk, r, m) st.tab with
  | some c =>
    simp only [PMF.pure_bind, Nat.sub_self, Nat.sub_zero]
    rw [listIID_succ_bind]
  | none =>
    simp only [PMF.bind_map, PMF.bind_bind, Function.comp_def, trialOut]
    refine congrArg _ (funext fun w => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun cv => ?_)
    simp only [show st.cnt + 1 - st.cnt = 1 by omega, Nat.add_sub_cancel]

/-- **The signing loop with the tuple.** Running the loop on a tuple of `n ≥ C_s - cnt` i.i.d.
samples gives the loop of the game with fresh samples, and leaves an i.i.d. tuple of the unused
samples. -/
theorem loopT_joint (m : M) : ∀ (ℓ : ℕ) (st : St PK M Salt C T) (n : ℕ), st.cnt ≤ Cs →
    Cs - st.cnt ≤ n →
      (listIID D n).bind (fun τ => S.loopT Cs pk use m ℓ (st, τ)) =
        (signLoop false (S.trial false Cs pre pk (D.bind use) m) m ℓ st).bind fun y =>
          (listIID D (n - (y.2.cnt - st.cnt))).map fun τ => (y.1, (y.2, τ))
  | 0, st, n, _, _ => by
    simp only [loopT, signLoop, PMF.pure_bind, St.addSig_cnt, Nat.sub_self, Nat.sub_zero]
    rw [← PMF.bind_pure_comp]
    rfl
  | ℓ + 1, st, n, hst, hn => by
    by_cases hC : Cs ≤ st.cnt
    · simp only [loopT, signLoop, trialT, trial, hC, Bool.false_eq_true, ↓reduceIte,
        PMF.pure_bind, St.ok, Bool.not_true, Bool.false_and, true_and, Nat.sub_self,
        Nat.sub_zero]
      rw [← PMF.bind_pure_comp]
      rfl
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [loopT, signLoop, PMF.bind_bind]
    rw [S.trialT_joint Cs pk pre D use m st n' hC]
    refine bind_congr_support _ _ _ fun y hy => ?_
    have hle : st.cnt ≤ y.2.cnt := (S.trial_flagLe false Cs pre pk _ m st y hy).2.2
    have hy1 : y.2.cnt ≤ st.cnt + 1 := by
      unfold trial at hy
      simp only [Bool.false_eq_true, hC, ↓reduceIte, trialCore, PMF.mem_support_bind_iff] at hy
      obtain ⟨r, -, hr⟩ := hy
      split at hr
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hr
        subst hr; simp
      · simp only [PMF.support_map, Set.mem_image] at hr
        obtain ⟨cv, -, rfl⟩ := hr; simp [trialOut]
    by_cases hd : y.2.ok = false
    · simp only [hd, and_self, ↓reduceIte, PMF.pure_bind]
      rw [← PMF.bind_pure_comp]
      rfl
    · have hd' : y.2.ok = true := by simpa using hd
      rcases y with ⟨_ | σ, st'⟩
      · simp only at hd'
        simp only [hd', Bool.true_eq_false, and_false, ↓reduceIte]
        simp only at hle hy1
        rw [loopT_joint m ℓ st' _ (by omega) (by omega)]
        refine bind_congr_support _ _ _ fun z hz => ?_
        have hz' := (signLoop_flagLe false _ (S.trial_flagLe false Cs pre pk _ m) m ℓ st' z
          hz).2.2
        congr 2
        omega
      · simp only at hd'
        simp only [hd', Bool.true_eq_false, and_false, ↓reduceIte, PMF.pure_bind, St.addSig_cnt]
        rw [← PMF.bind_pure_comp]
        rfl

end Tape

section Run

variable {W : Type} (Cs : ℕ) (pk : PK) (pre : C → PMF V) (cs : PMF (C × V))

omit [Inhabited C] in
lemma signLoop_false_cnt_le (m : M) : ∀ (ℓ : ℕ) (st : St PK M Salt C T), st.cnt ≤ Cs →
    ∀ x ∈ (signLoop false (S.trial false Cs pre pk cs m) m ℓ st).support, x.2.cnt ≤ Cs := by
  have htr : ∀ (st : St PK M Salt C T), st.cnt ≤ Cs →
      ∀ y ∈ (S.trial false Cs pre pk cs m st).support, y.2.cnt ≤ Cs := by
    intro st hst y hy
    unfold trial at hy
    simp only [Bool.false_eq_true, ↓reduceIte] at hy
    split_ifs at hy with hC
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy; subst hy; exact hst
    · unfold trialCore at hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨r, -, hr⟩ := hy
      split at hr
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.support_pure,
          Set.mem_singleton_iff] at hr
        subst hr; exact hst
      · simp only [PMF.support_map, Set.mem_image] at hr
        obtain ⟨cv, -, rfl⟩ := hr
        simp only [trialOut]; omega
  intro ℓ
  induction ℓ with
  | zero =>
    intro st hst x hx
    simp only [signLoop, PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hst
  | succ ℓ ih =>
    intro st hst x hx
    simp only [signLoop, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have hy' := htr st hst y hy
    split_ifs at hx
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy'
    · split at hx
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hy'
      · exact ih y.2 hy' x hx

variable (D : PMF W) (use : W → PMF (C × V))

/-- **The game reads the tuple.** Running `G` with the sampler `w ← D, (c, s) ← use(w)` is the
same as sampling a tuple of `n ≥ C_s - cnt` i.i.d. samples from `D` and running the game that
reads them in order. -/
theorem run_tape_eq (L : ℕ) {α : Type} (t : OC (Qry PK M Salt) (Ans PK M Salt C T) α) :
    ∀ (st : St PK M Salt C T) (n : ℕ), st.cnt ≤ Cs → Cs - st.cnt ≤ n →
      (listIID D n).bind (fun τ =>
          (run (S.implT Cs pk use L) t (st, τ)).map fun x => (x.1, x.2.1)) =
        run (S.impl false Cs L pre pk (D.bind use) hashLazy) t st := by
  induction t with
  | ret a =>
    intro st n _ _
    simp [run_ret, PMF.pure_map, PMF.bind_const]
  | query q k ih =>
    intro st n hst hn
    cases q with
    | sign m =>
      by_cases hd : st.ok = false
      · change (listIID D n).bind (fun τ => ((S.implT Cs pk use L (Qry.sign m) (st, τ)).bind
            fun y => run (S.implT Cs pk use L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
          (S.signImpl false Cs L pre pk (D.bind use) st m).bind fun y =>
            run (S.impl false Cs L pre pk (D.bind use) hashLazy) (k y.1) y.2
        simp only [implT, signImpl, hd, ↓reduceIte, and_self, PMF.pure_bind]
        exact ih default st n hst hn
      · have hd' : st.ok = true := by simpa using hd
        change (listIID D n).bind (fun τ => ((S.implT Cs pk use L (Qry.sign m) (st, τ)).bind
            fun y => run (S.implT Cs pk use L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
          (S.signImpl false Cs L pre pk (D.bind use) st m).bind fun y =>
            run (S.impl false Cs L pre pk (D.bind use) hashLazy) (k y.1) y.2
        simp only [implT, signImpl, hd', Bool.true_eq_false, ↓reduceIte, and_false]
        change ((listIID D n).bind fun τ => ((S.loopT Cs pk use m L (st, τ)).bind
            fun y : (Salt × T) × (St PK M Salt C T × List W) =>
              run (S.implT Cs pk use L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
          (signLoop false (S.trial false Cs pre pk (D.bind use) m) m L st).bind
            fun y : (Salt × T) × St PK M Salt C T =>
              run (S.impl false Cs L pre pk (D.bind use) hashLazy) (k y.1) y.2
        simp only [PMF.map_bind]
        rw [← PMF.bind_bind, S.loopT_joint Cs pk pre D use m L st n hst hn, PMF.bind_bind]
        refine bind_congr_support _ _ _ fun y hy => ?_
        have h1 := S.signLoop_false_cnt_le Cs pk pre _ m L st hst y hy
        have h2 := (signLoop_flagLe false _ (S.trial_flagLe false Cs pre pk _ m) m L st y
          hy).2.2
        rw [PMF.bind_map]
        exact ih y.1 y.2 _ h1 (by omega)
    | hash x =>
      change (listIID D n).bind (fun τ => (((hashImpl false (hashLazy (C := C)) st x).map
          fun y => (y.1, (y.2, τ))).bind
            fun y => run (S.implT Cs pk use L) (k y.1) y.2).map fun x => (x.1, x.2.1)) =
        (hashImpl false hashLazy st x).bind fun y =>
          run (S.impl false Cs L pre pk (D.bind use) hashLazy) (k y.1) y.2
      simp only [PMF.bind_map, PMF.map_bind]
      rw [PMF.bind_comm]
      refine bind_congr_support _ _ _ fun y hy => ?_
      have h1 := (hashImpl_preserves false st x y hy).1
      exact ih y.1 y.2 n (by omega) (by omega)

end Run

/-! ### The game as a randomised function of the tuple -/

/-- The game `G₂`–`G₄` run on the key `k = (B, h)` with the tuple entries `τ = (w₁, …, w_Q)`. -/
def gameT {W : Type} (A : Adversary PK M Salt C T) (Cs L : ℕ)
    (use : SK × PK → W → PMF (C × V)) (k : SK × PK) (τ : List W) :
    PMF (Outcome PK M Salt C T) :=
  (A k.2).bind fun t =>
    (run (S.implT Cs k.2 (use k) L) (withVer k.2 t) (St.init, τ)).map fun x => (k.2, (x.1, x.2.1))

/-- **The game is a randomised function of the tuple `((B, h), w₁, …, w_{C_s})`.** -/
theorem game_eq_tupLaw {W : Type} (A : Adversary PK M Salt C T) (Cs L : ℕ) (D : SK × PK → PMF W)
    (use : SK × PK → W → PMF (C × V)) :
    S.game A false Cs L (fun sk pk => (D (sk, pk)).bind (use (sk, pk))) hashLazy =
      (tupleLaw (keyCond S.gen D) (Cs + 1)).bind fun x =>
        S.gameT A Cs L use (tupKey Cs x) (tupList Cs x) := by
  have hmap : (tupleLaw (keyCond S.gen D) (Cs + 1)).bind (fun x =>
        S.gameT A Cs L use (tupKey Cs x) (tupList Cs x)) =
      ((tupleLaw (keyCond S.gen D) (Cs + 1)).map fun x => (tupKey Cs x, tupList Cs x)).bind
        fun kτ => S.gameT A Cs L use kτ.1 kτ.2 := by
    rw [PMF.bind_map]; rfl
  rw [hmap, tupLaw_keyCond, PMF.bind_bind]
  unfold game
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def, gameT]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun t => ?_)
  rw [← S.run_tape_eq Cs k.2 (S.preSmp k.1) (D k) (use k) L (withVer k.2 t) St.init Cs
    (by simp [St.init]) (by simp [St.init]), PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

end Scheme

end Falcon
