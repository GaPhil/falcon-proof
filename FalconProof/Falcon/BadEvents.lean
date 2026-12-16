import FalconProof.Falcon.Coupling
import FalconProof.Game.Expect

/-!
# Helpers for the bad events of Claims 1 and 2

* `csReal_short_ge`: a real repetition is short with probability `≥ p`.
* `hashImpl_preserves`: hash calls keep the counter and the flags.
* `kColl`, `kColl_step`, `tsum_salt_le`: the collision budget
  `(C_s - cnt) · (|table| + (C_s - cnt) + remaining hash queries) / |Salt|` of Claim 2.

The potentials themselves are in `Game1.lean`.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- `Pr_{csReal}[s short] ≥ p` if every `PreSmp(c)` is short with probability `≥ p`. -/
lemma csReal_short_ge (sk : SK) (pk : PK) {p : ℝ≥0∞}
    (hp : ∀ c, p ≤ (S.preSmp sk c).toOuterMeasure {s | S.short s = true}) :
    p ≤ (S.csReal sk pk).toOuterMeasure {cv | S.short cv.2 = true} := by
  rw [csReal, pjoint, PMF.toOuterMeasure_bind_apply]
  calc p = ∑' c, (PMF.uniformOfFintype C) c * p := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun c => by
        rw [PMF.toOuterMeasure_map_apply]
        exact mul_le_mul_right (hp c) _

/-! ### Hash calls preserve the counters and flags -/

omit [Fintype Salt] [Nonempty Salt] [Inhabited Salt] [Inhabited C] [Inhabited T] in
lemma hashLazy_preserves (st : St PK M Salt C T) (x : PK × Salt × M) :
    ∀ y ∈ (hashLazy st x).support, y.2.cnt = st.cnt ∧ y.2.ovr = st.ovr ∧ y.2.coll = st.coll ∧
      y.2.tab.length ≤ st.tab.length + 1 := by
  intro y hy
  unfold hashLazy at hy
  split at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨c, -, rfl⟩ := hy
    simp

lemma hashImpl_preserves (ghost : Bool) (st : St PK M Salt C T) (x : PK × Salt × M) :
    ∀ y ∈ (hashImpl ghost hashLazy st x).support, y.2.cnt = st.cnt ∧ y.2.ovr = st.ovr ∧
      y.2.coll = st.coll ∧ y.2.tab.length ≤ st.tab.length + 1 := by
  intro y hy
  unfold hashImpl at hy
  split_ifs at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy; simp
  · exact hashLazy_preserves st x y hy

/-- In dead mode a hash call from `st` returns `st` unchanged. -/
lemma tsum_hashImpl_mul_le (st : St PK M Salt C T) (x : PK × Salt × M)
    (g : C × St PK M Salt C T → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ y ∈ (hashImpl false hashLazy st x).support, g y ≤ c) :
    ∑' y, hashImpl false hashLazy st x y * g y ≤ c :=
  tsum_mul_le_of_le _ fun y hy => h y ((PMF.mem_support_iff _ _).2 hy)

/-! ### Claim 2: salt collisions -/

omit [Fintype Salt] [Nonempty Salt] [DecidableEq PK] [DecidableEq M] in
/-- At most `|table|` salts hit an existing table entry for `(pk, ·, m)`. -/
lemma card_lookup_isSome_le [DecidableEq PK] [DecidableEq M] [Fintype Salt] (pk : PK) (m : M) :
    ∀ tab : List ((PK × Salt × M) × C),
      (Finset.univ.filter fun r : Salt => (List.lookup (pk, r, m) tab).isSome).card ≤ tab.length
  | [] => by simp
  | (k, v) :: tab => by
    have ih := card_lookup_isSome_le pk m tab
    calc (Finset.univ.filter fun r : Salt => (List.lookup (pk, r, m) ((k, v) :: tab)).isSome).card
        ≤ (Finset.univ.filter fun r : Salt => (pk, r, m) = k ∨
            (List.lookup (pk, r, m) tab).isSome).card := by
          refine Finset.card_le_card fun r hr => ?_
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_cases hk : (pk, r, m) = k
          · exact Or.inl hk
          · right
            have hbeq : ((pk, r, m) == k) = false := beq_false_of_ne hk
            have := hr.2
            rw [List.lookup_cons, hbeq] at this
            exact this
      _ ≤ (Finset.univ.filter fun r : Salt => (pk, r, m) = k).card +
            (Finset.univ.filter fun r : Salt => (List.lookup (pk, r, m) tab).isSome).card := by
          rw [Finset.filter_or]; exact Finset.card_union_le _ _
      _ ≤ 1 + tab.length := by
          gcongr
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have := ha.trans hb.symm
          simp only [Prod.mk.injEq] at this
          exact this.2.1
      _ = ((k, v) :: tab).length := by simp [add_comm]

/-- The collision budget of an alive state. -/
def kColl (Cs : ℕ) (qh : ℕ) (st : St PK M Salt C T) : ℝ≥0∞ :=
  ((Cs - st.cnt : ℕ) : ℝ≥0∞) * ((st.tab.length + (Cs - st.cnt) + qh : ℕ) : ℝ≥0∞) /
    (Fintype.card Salt : ℝ≥0∞)

/-- One fresh trial: the collision budget splits as `|tab|/|Salt| + (C_s - cnt - 1) N/|Salt|`. -/
lemma kColl_step (Cs qh : ℕ) (st : St PK M Salt C T) (hC : st.cnt < Cs) :
    (st.tab.length : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) +
      ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
        ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
      ≤ kColl Cs qh st := by
  unfold kColl
  have hN : st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh = st.tab.length + (Cs - st.cnt) + qh := by
    omega
  have hn : Cs - st.cnt = (Cs - (st.cnt + 1)) + 1 := by omega
  rw [hN, ENNReal.div_add_div_same, hn]
  refine ENNReal.div_le_div_right ?_ _
  generalize Cs - (st.cnt + 1) = n
  generalize st.tab.length = L
  push_cast
  calc (L : ℝ≥0∞) + (n : ℝ≥0∞) * ((L : ℝ≥0∞) + ((n : ℝ≥0∞) + 1) + qh)
      ≤ ((L : ℝ≥0∞) + ((n : ℝ≥0∞) + 1) + qh) + (n : ℝ≥0∞) * ((L : ℝ≥0∞) + ((n : ℝ≥0∞) + 1) + qh) := by
        gcongr
        calc (L : ℝ≥0∞) ≤ L + ((n : ℝ≥0∞) + 1) := le_self_add
          _ ≤ _ := le_self_add
    _ = ((n : ℝ≥0∞) + 1) * ((L : ℝ≥0∞) + ((n : ℝ≥0∞) + 1) + qh) := by ring

/-- Counting step of Claim 2: a fresh salt hits one of the `|tab|` existing entries with
probability at most `|tab|/|Salt|`. -/
lemma tsum_salt_le (Cs : ℕ) (pk : PK) (m : M) (st : St PK M Salt C T) (qh : ℕ)
    (hC : ¬ Cs ≤ st.cnt) :
    ∑' r, (PMF.uniformOfFintype Salt) r *
        (if (List.lookup (pk, r, m) st.tab).isSome then 1 else
          ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
            ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
              (Fintype.card Salt : ℝ≥0∞)) ≤ kColl Cs qh st :=
  calc ∑' r, (PMF.uniformOfFintype Salt) r * _
    _ ≤ (st.tab.length : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) +
          ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
            ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
              (Fintype.card Salt : ℝ≥0∞) := by
        rw [tsum_fintype]
        simp only [PMF.uniformOfFintype_apply]
        calc ∑ r : Salt, (Fintype.card Salt : ℝ≥0∞)⁻¹ * _
            ≤ ∑ r : Salt, ((Fintype.card Salt : ℝ≥0∞)⁻¹ *
                (if (List.lookup (pk, r, m) st.tab).isSome then 1 else 0) +
              (Fintype.card Salt : ℝ≥0∞)⁻¹ *
                (((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
                  ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
                    (Fintype.card Salt : ℝ≥0∞))) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← mul_add]
              gcongr
              split_ifs <;> simp
          _ = (Finset.univ.filter fun r : Salt =>
                  (List.lookup (pk, r, m) st.tab).isSome).card *
                (Fintype.card Salt : ℝ≥0∞)⁻¹ +
              ((Cs - (st.cnt + 1) : ℕ) : ℝ≥0∞) *
                ((st.tab.length + 1 + (Cs - (st.cnt + 1)) + qh : ℕ) : ℝ≥0∞) /
                  (Fintype.card Salt : ℝ≥0∞) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                ENNReal.inv_mul_cancel (by simp) (by simp), one_mul, Finset.sum_boole,
                mul_comm]
          _ ≤ _ := by
              gcongr
              · rw [div_eq_mul_inv]
                gcongr
                exact_mod_cast card_lookup_isSome_le pk m st.tab
    _ ≤ kColl Cs qh st := kColl_step Cs qh st (by omega)

end Scheme

end Falcon
