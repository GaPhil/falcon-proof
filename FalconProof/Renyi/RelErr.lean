import FalconProof.Renyi.PMF

/-!
# Relative error and the optimal Rényi order

* Definition 9 (relative error): `pRelErr P Q = max_{x ∈ sup(P)} |P x - Q x|/Q x`. The
  hypothesis `δ_RE ≤ δ` of Lemma 7, Corollary 1 and the proofs of Lemmas 8 and 12 is used in
  pointwise form, `PRelErrLe P Q δ`: `|P x - Q x| ≤ δ Q x` for all `x`
  (`pRelErr_le_of_PRelErrLe`; for `sup(P) = sup(Q)` the converse, `PRelErrLe_of_pRelErr_le`).
* Lemma 10 (relative error for tail bounds, `lemma10`), proved from `R_∞(P ‖ Q) ≤ 1 + δ` and
  Lemma 14 for `R_∞`.
* Lemma 6 (relative error ⇒ Rényi, `lemma6`): for `sup(P) = sup(Q)`, `δ = δ_RE(P, Q) > 0` and
  `a ≥ 2`, `R_a(P ‖ Q) ≤ 1 + a δ²/2`. Its proof bounds the power sum,
  `R_a^(a-1) ≤ (1 + a δ²/2)^(a-1)`, for `δ_RE ≤ δ` (`lemma6_rsum`).
* Lemma 11 (optimal Rényi order, `lemma11`), with the step of its proof for one order `a`
  (`lemma11_mul`).
-/

open Finset Real
open scoped ENNReal

noncomputable section

namespace Falcon

variable {α : Type*} [Fintype α]

open FinDist

section PMF

variable {β : Type*}

/-- `δ_RE(P, Q) ≤ δ` (Definition 9) in pointwise form: `|P(x) - Q(x)| ≤ δ Q(x)` for all `x`. -/
def PRelErrLe (P Q : PMF β) (δ : ℝ) : Prop :=
  ∀ x, |(P x).toReal - (Q x).toReal| ≤ δ * (Q x).toReal

/-- Definition 9 (relative error) for `PMF`s:
`δ_RE(P, Q) = max_{x ∈ sup(P)} |P(x) - Q(x)| / Q(x)`. -/
def pRelErr (P Q : PMF β) : ℝ≥0∞ :=
  ⨆ x ∈ P.support, ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal)

lemma support_subset_of_PRelErrLe {P Q : PMF β} {δ : ℝ} (h : PRelErrLe P Q δ) :
    P.support ⊆ Q.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  intro hQ
  have h1 := (abs_le.1 (h x)).2
  rw [hQ, ENNReal.toReal_zero, mul_zero, sub_zero] at h1
  exact hx ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h1 ENNReal.toReal_nonneg)
    |>.resolve_right (P.apply_ne_top x))

/-- `|P - Q| ≤ δ Q` with `δ < 1` gives `sup(P) = sup(Q)`. -/
lemma support_eq_of_PRelErrLe {P Q : PMF β} {δ : ℝ} (h : PRelErrLe P Q δ)
    (hδ : δ < 1) : P.support = Q.support := by
  refine le_antisymm (support_subset_of_PRelErrLe h) fun x hx => ?_
  rw [PMF.mem_support_iff] at hx ⊢
  intro hP
  have hq : 0 < (Q x).toReal := ENNReal.toReal_pos hx (Q.apply_ne_top x)
  have h1 := (abs_le.1 (h x)).1
  rw [hP, ENNReal.toReal_zero] at h1
  nlinarith

/-- `|P x - Q x| ≤ δ Q x` for all `x` gives `δ_RE(P, Q) ≤ δ`. -/
lemma pRelErr_le_of_PRelErrLe {P Q : PMF β} {δ : ℝ} (h : PRelErrLe P Q δ) :
    pRelErr P Q ≤ ENNReal.ofReal δ := by
  refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
  have hq : 0 < (Q x).toReal := ENNReal.toReal_pos
    ((PMF.mem_support_iff _ _).1 (support_subset_of_PRelErrLe h hx)) (Q.apply_ne_top x)
  rw [div_le_iff₀ hq]
  exact h x

/-- For `sup(P) = sup(Q)` (Definition 9) and `δ ≥ 0`, `δ_RE(P, Q) ≤ δ` gives
`|P x - Q x| ≤ δ Q x` for all `x`. -/
lemma PRelErrLe_of_pRelErr_le {P Q : PMF β} {δ : ℝ} (hδ : 0 ≤ δ) (hsup : P.support = Q.support)
    (h : pRelErr P Q ≤ ENNReal.ofReal δ) : PRelErrLe P Q δ := by
  intro x
  by_cases hx : x ∈ P.support
  · have hq : 0 < (Q x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (hsup ▸ hx)) (Q.apply_ne_top x)
    have h1 := (le_iSup₂ (f := fun x (_ : x ∈ P.support) =>
      ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal)) x hx).trans h
    rwa [ENNReal.ofReal_le_ofReal_iff hδ, div_le_iff₀ hq] at h1
  · have hQ : x ∉ Q.support := hsup ▸ hx
    rw [PMF.mem_support_iff, not_not] at hx hQ
    simp [hx, hQ]

/-- Proof of Lemma 10, first step: `R_∞(P ‖ Q) = max_{x ∈ sup(P)} P(x)/Q(x) ≤ 1 + δ`. -/
lemma prenyiInf_le_of_pRelErr {P Q : PMF β} (hsup : P.support ⊆ Q.support) {δ : ℝ≥0∞}
    (h : pRelErr P Q ≤ δ) : prenyiInf P Q ≤ 1 + δ := by
  refine iSup₂_le fun x hx => ?_
  have hq0 : Q x ≠ 0 := (PMF.mem_support_iff _ _).1 (hsup hx)
  have hq : 0 < (Q x).toReal := ENNReal.toReal_pos hq0 (Q.apply_ne_top x)
  have hx' : ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal) ≤ δ :=
    (le_iSup₂ (f := fun x (_ : x ∈ P.support) =>
      ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal)) x hx).trans h
  calc P x / Q x = ENNReal.ofReal ((P x).toReal / (Q x).toReal) := by
        rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_toReal (P.apply_ne_top x),
          ENNReal.ofReal_toReal (Q.apply_ne_top x)]
    _ ≤ ENNReal.ofReal (1 + |(P x).toReal - (Q x).toReal| / (Q x).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_add_div hq.ne', div_le_div_iff_of_pos_right hq]
        linarith [le_abs_self ((P x).toReal - (Q x).toReal)]
    _ = 1 + ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal) := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
    _ ≤ 1 + δ := by gcongr

/-- **Lemma 10 (relative error for tail bounds).** Let `P` and `Q` be two distributions with
`sup(P) = sup(Q)` and `δ_RE(P, Q) = δ`. Then for any `β ≥ 0`,
`Pr_{x ← P}[‖x‖₂ > β] ≤ Pr_{x ← Q}[‖x‖₂ > β] · (1 + δ)`. As in the scheme (`Scheme.short`),
the test `‖x‖₂ ≤ β` is a predicate `short`, so the event is `short x = false`.
Proof: `R_∞(P ‖ Q) ≤ 1 + δ`, then Lemma 14 for `R_∞`. -/
theorem lemma10 (P Q : PMF β) (hsup : P.support = Q.support) {δ : ℝ≥0∞}
    (hδ : pRelErr P Q = δ) (short : β → Bool) :
    P.toOuterMeasure {x | short x = false} ≤
      Q.toOuterMeasure {x | short x = false} * (1 + δ) := by
  set E := {x | short x = false}
  have hac : PAbsCont P Q := fun x hx => by
    by_contra hP
    exact (PMF.mem_support_iff _ _).1 (hsup ▸ (PMF.mem_support_iff _ _).2 hP) hx
  -- the event inside `sup(Q)`, as Lemma 14 requires
  have hPE : P.toOuterMeasure (E ∩ Q.support) = P.toOuterMeasure E := by
    rw [← hsup, PMF.toOuterMeasure_apply_inter_support]
  have hQE : Q.toOuterMeasure (E ∩ Q.support) = Q.toOuterMeasure E :=
    PMF.toOuterMeasure_apply_inter_support Q E
  have h14 := (lemma14 (by norm_num : (1 : ℝ) < 2) hac (E ∩ Q.support)
    Set.inter_subset_right).2
  rw [hPE, hQE] at h14
  by_cases hQ0 : Q.toOuterMeasure E = 0
  · have : P.toOuterMeasure E = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff] at hQ0 ⊢
      rwa [hsup]
    rw [this]; exact zero_le
  rw [ENNReal.div_le_iff_le_mul (Or.inr (by
    rw [PMF.toOuterMeasure_apply]; exact Q.tsum_coe_indicator_ne_top E)) (Or.inr hQ0)] at h14
  exact h14.trans (by gcongr; exact prenyiInf_le_of_pRelErr hsup.le hδ.le)

/-! ### Lemma 6 -/

/-- Chord bound for the convex function `t ↦ t^a` on `[l, u] ⊆ [0, ∞)`. -/
lemma rpow_le_chord {a l u t : ℝ} (ha : 1 ≤ a) (hl : 0 ≤ l) (hlu : l < u) (hlt : l ≤ t)
    (htu : t ≤ u) : t ^ a ≤ ((u - t) * l ^ a + (t - l) * u ^ a) / (u - l) := by
  have hd : 0 < u - l := sub_pos.2 hlu
  have hc := (convexOn_rpow ha).2 (Set.mem_Ici.2 hl) (Set.mem_Ici.2 (hl.trans hlu.le))
    (div_nonneg (sub_nonneg.2 htu) hd.le) (div_nonneg (sub_nonneg.2 hlt) hd.le)
    (by field_simp; ring)
  have ht : (u - t) / (u - l) * l + (t - l) / (u - l) * u = t := by
    field_simp; ring
  simp only [smul_eq_mul] at hc
  rw [ht] at hc
  calc t ^ a ≤ (u - t) / (u - l) * l ^ a + (t - l) / (u - l) * u ^ a := hc
    _ = ((u - t) * l ^ a + (t - l) * u ^ a) / (u - l) := by field_simp

lemma pmf_summable_toReal (P : PMF β) : Summable fun x => (P x).toReal :=
  ENNReal.summable_toReal (by rw [P.tsum_coe]; exact ENNReal.one_ne_top)

lemma pmf_tsum_toReal (P : PMF β) : ∑' x, (P x).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, P.tsum_coe, ENNReal.toReal_one]

lemma pmf_hasSum_toReal (P : PMF β) : HasSum (fun x => (P x).toReal) 1 := by
  have := (pmf_summable_toReal P).hasSum
  rwa [pmf_tsum_toReal] at this

/-- A termwise real bound on `P(x)^a / Q(x)^(a-1)` gives a bound on `rsum`. -/
lemma rsum_le_of_term_le (P Q : PMF β) {a s : ℝ} (ha : 1 < a) (g : β → ℝ) (hg : HasSum g s)
    (hg0 : ∀ x, 0 ≤ g x) (hac : ∀ x, (Q x).toReal = 0 → (P x).toReal = 0)
    (hterm : ∀ x, 0 < (Q x).toReal →
      (Q x).toReal * ((P x).toReal / (Q x).toReal) ^ a ≤ g x) :
    rsum a P Q ≤ ENNReal.ofReal s := by
  have ha0 : 0 < a := by linarith
  have hle : ∀ x, P x ^ a / Q x ^ (a - 1) ≤ ENNReal.ofReal (g x) := by
    intro x
    set p := (P x).toReal
    set q := (Q x).toReal
    have hp : P x = ENNReal.ofReal p := (ENNReal.ofReal_toReal (P.apply_ne_top x)).symm
    have hq : Q x = ENNReal.ofReal q := (ENNReal.ofReal_toReal (Q.apply_ne_top x)).symm
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [hp, show p = 0 from hac x h0.symm, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos ha0,
        ENNReal.zero_div]
      exact zero_le
    · rw [hp, hq, ENNReal.ofReal_rpow_of_nonneg hp0 ha0.le,
        ENNReal.ofReal_rpow_of_nonneg hq0 (by linarith), ← ENNReal.ofReal_div_of_pos
          (rpow_pos_of_pos hpos _), ← mul_div_rpow_eq ha hp0 hq0 (fun h => absurd h hpos.ne')]
      exact ENNReal.ofReal_le_ofReal (hterm x hpos)
  calc rsum a P Q = ∑' x, P x ^ a / Q x ^ (a - 1) := rfl
    _ ≤ ∑' x, ENNReal.ofReal (g x) := ENNReal.tsum_le_tsum hle
    _ = ENNReal.ofReal (∑' x, g x) := (ENNReal.ofReal_tsum_of_nonneg hg0 hg.summable).symm
    _ = ENNReal.ofReal s := by rw [hg.tsum_eq]

/-- The function `h` of the proof of Lemma 6. -/
def lemma6H (a δ : ℝ) : ℝ :=
  (a - 1) * δ * ((1 + δ) ^ a + (1 - δ) ^ a) -
    (1 + a * δ ^ 2 / 2) * ((1 + δ) ^ (a - 1) - (1 - δ) ^ (a - 1))

/-- Proof of Lemma 6: `h(δ) ≥ 0` on `[0, 1]`, since `h(0) = 0` and
`h'(δ) = (a²-2)δ((1+δ)^(a-2) - (1-δ)^(a-2)) + ((a-2)(a+1)/2)δ²((1+δ)^(a-2) + (1-δ)^(a-2)) ≥ 0`. -/
lemma lemma6H_nonneg {a δ : ℝ} (ha : 2 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : 0 ≤ lemma6H a δ := by
  have hmono : MonotoneOn (lemma6H a) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun x => (a ^ 2 - 2) * x * ((1 + x) ^ (a - 2) - (1 - x) ^ (a - 2)) +
        (a - 2) * (a + 1) / 2 * x ^ 2 * ((1 + x) ^ (a - 2) + (1 - x) ^ (a - 2))) ?_ ?_ ?_
    · have ha0 : (0 : ℝ) ≤ a := by linarith
      have ha1 : (0 : ℝ) ≤ a - 1 := by linarith
      unfold lemma6H
      exact (by fun_prop (disch := assumption) : Continuous _).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hp : (1 + x) ≠ 0 := by linarith
      have hm : (1 - x) ≠ 0 := by linarith
      have dP : ∀ p : ℝ, HasDerivAt (fun y : ℝ => (1 + y) ^ p) (1 * p * (1 + x) ^ (p - 1)) x :=
        fun p => ((hasDerivAt_id x).const_add 1).rpow_const (Or.inl hp)
      have dM : ∀ p : ℝ, HasDerivAt (fun y : ℝ => (1 - y) ^ p) (-1 * p * (1 - x) ^ (p - 1)) x :=
        fun p => ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inl hm)
      have hd := ((((hasDerivAt_id x).const_mul (a - 1)).mul ((dP a).add (dM a))).sub
        ((((hasDerivAt_id x).pow 2).const_mul a |>.div_const 2 |>.const_add 1).mul
          ((dP (a - 1)).sub (dM (a - 1)))))
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      have e1 : ∀ y : ℝ, 0 < y → y ^ a = y ^ 2 * y ^ (a - 2) := fun y hy => by
        rw [← rpow_natCast, ← rpow_add hy]; norm_num
      have e2 : ∀ y : ℝ, 0 < y → y ^ (a - 1) = y * y ^ (a - 2) := fun y hy => by
        rw [show a - 1 = 1 + (a - 2) by ring, rpow_add hy, rpow_one]
      have e3 : a - 1 - 1 = a - 2 := by ring
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id, e3, e1 (1 + x) (by linarith),
        e1 (1 - x) (by linarith), e2 (1 + x) (by linarith), e2 (1 - x) (by linarith)]
      push_cast
      ring
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have h1 : (1 - x) ^ (a - 2) ≤ (1 + x) ^ (a - 2) :=
        rpow_le_rpow (by linarith) (by linarith) (by linarith)
      have h2 : 0 ≤ (1 - x) ^ (a - 2) := rpow_nonneg (by linarith) _
      have h3 : 0 ≤ a ^ 2 - 2 := by nlinarith
      have h4 : 0 ≤ (a - 2) * (a + 1) / 2 := by
        have : 0 ≤ a - 2 := by linarith
        positivity
      have : 0 ≤ (a ^ 2 - 2) * x * ((1 + x) ^ (a - 2) - (1 - x) ^ (a - 2)) :=
        mul_nonneg (mul_nonneg h3 hx0.le) (by linarith)
      have : 0 ≤ (a - 2) * (a + 1) / 2 * x ^ 2 * ((1 + x) ^ (a - 2) + (1 - x) ^ (a - 2)) :=
        mul_nonneg (mul_nonneg h4 (sq_nonneg x)) (by linarith)
      linarith
  have h0 : lemma6H a 0 = 0 := by simp [lemma6H]
  rw [← h0]
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0

/-- Proof of Lemma 6, last step: `((1+δ)^a + (1-δ)^a)/2 ≤ (1 + aδ²/2)^(a-1)` for `δ ∈ [0, 1]`
and `a ≥ 2`. Both sides equal `1` at `δ = 0`, and the logarithm of the left-hand side increases
at most as fast as that of the right-hand side, because `h ≥ 0` (`lemma6H_nonneg`). -/
lemma chord_le_one_add_sq {a δ : ℝ} (ha : 2 ≤ a) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ((1 + δ) ^ a + (1 - δ) ^ a) / 2 ≤ (1 + a * δ ^ 2 / 2) ^ (a - 1) := by
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have ha1 : (0 : ℝ) ≤ a - 1 := by linarith
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < ((1 + x) ^ a + (1 - x) ^ a) / 2 := fun x hx0 hx1 => by
    have := rpow_pos_of_pos (show (0 : ℝ) < 1 + x by linarith) a
    have := rpow_nonneg (show (0 : ℝ) ≤ 1 - x by linarith) a
    linarith
  have hT : ∀ x : ℝ, 0 < 1 + a * x ^ 2 / 2 := fun x => by positivity
  set F : ℝ → ℝ := fun x =>
    (a - 1) * log (1 + a * x ^ 2 / 2) - log (((1 + x) ^ a + (1 - x) ^ a) / 2)
  have hmono : MonotoneOn F (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun x => (a - 1) * ((a * (2 * x) / 2) / (1 + a * x ^ 2 / 2)) -
        ((a * (1 + x) ^ (a - 1) - a * (1 - x) ^ (a - 1)) / 2) / (((1 + x) ^ a + (1 - x) ^ a) / 2))
      ?_ ?_ ?_
    · refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
        (ContinuousOn.log (by fun_prop) fun x _ => (hT x).ne')) (ContinuousOn.log ?_
          fun x hx => (hS x hx.1 hx.2).ne')
      exact (by fun_prop (disch := assumption) : Continuous fun x : ℝ =>
        ((1 + x) ^ a + (1 - x) ^ a) / 2).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have hp : (1 + x) ≠ 0 := by linarith
      have hm : (1 - x) ≠ 0 := by linarith
      have dP := ((hasDerivAt_id x).const_add 1).rpow_const (p := a) (Or.inl hp)
      have dM := ((hasDerivAt_id x).const_sub 1).rpow_const (p := a) (Or.inl hm)
      have dT := (((hasDerivAt_id x).pow 2).const_mul a |>.div_const 2 |>.const_add 1)
      have hd := (((dT.log (hT x).ne')).const_mul (a - 1)).sub
        ((((dP.add dM).div_const 2)).log (hS x hx0.le hx1.le).ne')
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [Pi.add_apply, Pi.pow_apply, id]
      push_cast
      ring
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      have key := mul_nonneg ha0 (lemma6H_nonneg ha hx0.le hx1.le)
      unfold lemma6H at key
      rw [sub_nonneg, mul_div_assoc', div_le_div_iff₀ (hS x hx0.le hx1.le) (hT x)]
      nlinarith [key]
  have hF : 0 ≤ F δ := by
    have h0 : F 0 = 0 := by simp [F]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hδ0, hδ1⟩ hδ0
  have hlog : log (((1 + δ) ^ a + (1 - δ) ^ a) / 2) ≤ log ((1 + a * δ ^ 2 / 2) ^ (a - 1)) := by
    rw [log_rpow (hT δ)]; simp only [F] at hF; linarith
  exact (log_le_log_iff (hS δ hδ0 hδ1) (rpow_pos_of_pos (hT δ) _)).1 hlog

/-- **Proof of Lemma 6, for the power sum `rsum = R_a^(a-1)`.** If `δ_RE(P, Q) ≤ δ` with
`δ > 0`, then for all `a ≥ 2`, `R_a(P ‖ Q)^(a-1) ≤ (1 + aδ²/2)^(a-1)`: the case `δ > 1`, and for
`δ ≤ 1` the convexity of `y ↦ y^a` and `chord_le_one_add_sq`. -/
theorem lemma6_rsum (P Q : PMF β) {δ a : ℝ} (h : PRelErrLe P Q δ) (hδ : 0 < δ) (ha : 2 ≤ a) :
    rsum a P Q ≤ ENNReal.ofReal ((1 + a * δ ^ 2 / 2) ^ (a - 1)) := by
  have ha1 : 1 < a := by linarith
  have hlo : ∀ x, (1 - δ) * (Q x).toReal ≤ (P x).toReal := fun x => by
    linarith [(abs_le.1 (h x)).1]
  have hhi : ∀ x, (P x).toReal ≤ (1 + δ) * (Q x).toReal := fun x => by
    linarith [(abs_le.1 (h x)).2]
  have hac : ∀ x, (Q x).toReal = 0 → (P x).toReal = 0 := fun x hx =>
    le_antisymm (by simpa [hx] using hhi x) ENNReal.toReal_nonneg
  have hP := pmf_hasSum_toReal P
  have hQ := pmf_hasSum_toReal Q
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · -- `δ > 1`: `R_a^(a-1) = ∑ P (P/Q)^(a-1) ≤ (1+δ)^(a-1)`, and `1 + δ ≤ 1 + aδ²/2`
    have hpow : (1 + δ) ^ (a - 1) ≤ (1 + a * δ ^ 2 / 2) ^ (a - 1) :=
      rpow_le_rpow (by linarith) (by nlinarith) (by linarith)
    refine (rsum_le_of_term_le P Q ha1 (fun x => (1 + δ) ^ (a - 1) * (P x).toReal)
      (by simpa using hP.mul_left ((1 + δ) ^ (a - 1)))
      (fun x => mul_nonneg (rpow_nonneg (by linarith) _) ENNReal.toReal_nonneg) hac
      fun x hpos => ?_).trans (ENNReal.ofReal_le_ofReal hpow)
    set p := (P x).toReal
    set q := (Q x).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hr0 : 0 ≤ p / q := div_nonneg hp0 hpos.le
    have hr : p / q ≤ 1 + δ := by rw [div_le_iff₀ hpos]; linarith [hhi x]
    calc q * (p / q) ^ a = p * (p / q) ^ (a - 1) := by
          rw [show a = 1 + (a - 1) by ring, rpow_add' hr0 (by linarith), rpow_one]
          · field_simp; ring_nf
      _ ≤ p * (1 + δ) ^ (a - 1) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow hr0 hr (by linarith)) hp0
      _ = (1 + δ) ^ (a - 1) * p := mul_comm _ _
  · -- `δ ≤ 1`: `P/Q` is a convex combination of `1 - δ` and `1 + δ`, and `y ↦ y^a` is convex
    set g : β → ℝ := fun x =>
      (((1 + δ) * (Q x).toReal - (P x).toReal) * (1 - δ) ^ a +
        ((P x).toReal - (1 - δ) * (Q x).toReal) * (1 + δ) ^ a) / (2 * δ)
    have hg : HasSum g (((1 + δ) ^ a + (1 - δ) ^ a) / 2) := by
      have := ((((hQ.mul_left (1 + δ)).sub hP).mul_right ((1 - δ) ^ a)).add
        ((hP.sub (hQ.mul_left (1 - δ))).mul_right ((1 + δ) ^ a))).div_const (2 * δ)
      convert this using 1
      rw [eq_div_iff (by positivity)]
      ring
    have hg0 : ∀ x, 0 ≤ g x := fun x => by
      have h1 := hlo x; have h2 := hhi x
      have : 0 ≤ (1 - δ) ^ a := rpow_nonneg (by linarith) _
      have : 0 ≤ (1 + δ) ^ a := rpow_nonneg (by linarith) _
      exact div_nonneg (by nlinarith) (by positivity)
    refine (rsum_le_of_term_le P Q ha1 g hg hg0 hac fun x hpos => ?_).trans
      (ENNReal.ofReal_le_ofReal (chord_le_one_add_sq ha hδ.le hδ1))
    set p := (P x).toReal
    set q := (Q x).toReal
    have hlt : 1 - δ ≤ p / q := by rw [le_div_iff₀ hpos]; linarith [hlo x]
    have hut : p / q ≤ 1 + δ := by rw [div_le_iff₀ hpos]; linarith [hhi x]
    have hc := rpow_le_chord ha1.le (by linarith) (by linarith) hlt hut
    calc q * (p / q) ^ a
        ≤ q * (((1 + δ - p / q) * (1 - δ) ^ a + (p / q - (1 - δ)) * (1 + δ) ^ a) /
            (1 + δ - (1 - δ))) := mul_le_mul_of_nonneg_left hc hpos.le
      _ = g x := by
          simp only [g, p, q]
          rw [show 1 + δ - (1 - δ) = 2 * δ by ring, mul_div_assoc']
          congr 1
          have e : q * (p / q) = p := mul_div_cancel₀ p hpos.ne'
          linear_combination ((1 + δ) ^ a - (1 - δ) ^ a) * e

/-- **Lemma 6 (relative error, adapted from [Pre17, Lem. 3]).** Let `P, Q` be two
distributions with `sup(P) = sup(Q)` and `δ = δ_RE(P, Q) > 0`. Then for all `a ∈ [2, ∞)`,
`R_a(P ‖ Q) ≤ 1 + aδ²/2`. -/
theorem lemma6 (P Q : PMF β) (hsup : P.support = Q.support) {δ a : ℝ}
    (hδ : pRelErr P Q = ENNReal.ofReal δ) (hδ0 : 0 < δ) (ha : 2 ≤ a) :
    prenyi a P Q ≤ ENNReal.ofReal (1 + a * δ ^ 2 / 2) := by
  have ha1 : 0 < a - 1 := by linarith
  have hT : 0 ≤ 1 + a * δ ^ 2 / 2 := by positivity
  -- `1 - δ ≤ P(x)/Q(x) ≤ 1 + δ` for all `x ∈ sup(Q)`
  have h : PRelErrLe P Q δ := fun x => by
    by_cases hx : x ∈ P.support
    · have hq : 0 < (Q x).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (hsup ▸ hx)) (Q.apply_ne_top x)
      have h1 := (le_iSup₂ (f := fun x (_ : x ∈ P.support) =>
        ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal)) x hx).trans hδ.le
      rwa [ENNReal.ofReal_le_ofReal_iff hδ0.le, div_le_iff₀ hq] at h1
    · have hQ : x ∉ Q.support := hsup ▸ hx
      rw [PMF.mem_support_iff, not_not] at hx hQ
      simp [hx, hQ]
  calc prenyi a P Q = rsum a P Q ^ (1 / (a - 1)) := rfl
    _ ≤ ENNReal.ofReal ((1 + a * δ ^ 2 / 2) ^ (a - 1)) ^ (1 / (a - 1)) :=
        ENNReal.rpow_le_rpow (lemma6_rsum P Q h hδ0 ha) (by positivity)
    _ = ENNReal.ofReal (1 + a * δ ^ 2 / 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg hT _) (by positivity), ← rpow_mul hT,
          mul_one_div_cancel ha1.ne', rpow_one]

/-- `δ_RE(P, Q) = 0` and `sup(P) = sup(Q)` give `P = Q`, so `R_a(P ‖ Q) = 1`. The proof of
Lemma 8 uses it for the case `δ_RE = 0`, which Lemma 6 excludes. -/
lemma eq_of_pRelErr_eq_zero {P Q : PMF β} (hsup : P.support = Q.support)
    (h : pRelErr P Q = 0) : P = Q := by
  ext x
  by_cases hx : x ∈ P.support
  · have hq : 0 < (Q x).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (hsup ▸ hx)) (Q.apply_ne_top x)
    have h1 := (le_iSup₂ (f := fun x (_ : x ∈ P.support) =>
      ENNReal.ofReal (|(P x).toReal - (Q x).toReal| / (Q x).toReal)) x hx).trans h.le
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, div_le_iff₀ hq, zero_mul,
      abs_nonpos_iff, sub_eq_zero] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).1 h1
  · have hQ : x ∉ Q.support := hsup ▸ hx
    rw [PMF.mem_support_iff, not_not] at hx hQ
    rw [hx, hQ]

end PMF

/-- A `FinDist` as a `PMF`. -/
def FinDist.toPMF (P : FinDist α) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (P x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => P.nonneg x, P.sum_eq_one, ENNReal.ofReal_one])

lemma FinDist.toPMF_toReal (P : FinDist α) (x : α) : (P.toPMF x).toReal = P x := by
  simp [FinDist.toPMF, P.nonneg x]

/-! ### Lemma 11: optimal Rényi order -/

/-- **Lemma 11 (optimal Rényi order), proof.** If `Pr[E₁] ≥ 2^-λ`, `R ≥ 1` and
`Pr[E₂] ≤ R^Q · Pr[E₁]^((a-1)/a)`, then `Pr[E₂] ≤ R^Q · 2^(λ/a) · Pr[E₁]`. -/
theorem lemma11_mul {p₁ p₂ R a lam : ℝ} {Q : ℕ} (hp₁ : (2 : ℝ) ^ (-lam) ≤ p₁) (ha : 1 < a)
    (hR : 1 ≤ R) (h : p₂ ≤ R ^ Q * p₁ ^ ((a - 1) / a)) :
    p₂ ≤ R ^ Q * (2 : ℝ) ^ (lam / a) * p₁ := by
  have ha0 : 0 < a := by linarith
  have hm : 0 < p₁ := lt_of_lt_of_le (rpow_pos_of_pos two_pos _) hp₁
  have hRQ : 0 ≤ R ^ Q := pow_nonneg (by linarith) _
  have h2 : p₁ ^ (-(1 / a)) ≤ (2 : ℝ) ^ (lam / a) := by
    calc p₁ ^ (-(1 / a)) ≤ ((2 : ℝ) ^ (-lam)) ^ (-(1 / a)) :=
          rpow_le_rpow_of_nonpos (rpow_pos_of_pos two_pos _) hp₁
            (neg_nonpos.2 (one_div_nonneg.2 ha0.le))
      _ = (2 : ℝ) ^ (lam / a) := by
          rw [← rpow_mul two_pos.le]; congr 1; ring
  have h3 : p₁ ^ ((a - 1) / a) = p₁ ^ (-(1 / a)) * p₁ := by
    rw [← rpow_add_one hm.ne']; congr 1; field_simp; ring
  calc p₂ ≤ R ^ Q * p₁ ^ ((a - 1) / a) := h
    _ = R ^ Q * (p₁ ^ (-(1 / a)) * p₁) := by rw [h3]
    _ ≤ R ^ Q * ((2 : ℝ) ^ (lam / a) * p₁) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hm.le) hRQ
    _ = R ^ Q * (2 : ℝ) ^ (lam / a) * p₁ := by ring

/-- **Lemma 11 (optimal Rényi order).** Let `E₁, E₂` be two events with `Pr[E₁] ≥ 2^-λ`. Let
`Q ∈ ℕ` and, for every `a ∈ (1, ∞)`, let `R_a ∈ [1, ∞)` be such that
`Pr[E₂] ≤ R_a^Q · Pr[E₁]^((a-1)/a)`. Then
`-log Pr[E₂] ≥ -log Pr[E₁] - min_{a>1} {Q log R_a + λ/a}`, the minimum being the infimum.

Two differences from the paper's statement: `λ > 0` is not assumed, and `Pr[E₂] > 0` is
assumed, since Lean's `log 0 = 0` (the paper's `-log 0 = ∞` makes that case trivial). -/
theorem lemma11 {lam p₁ p₂ : ℝ} {Q : ℕ} (hp₁ : (2 : ℝ) ^ (-lam) ≤ p₁) (hp₂ : 0 < p₂)
    (R : ℝ → ℝ) (hR : ∀ a, 1 < a → 1 ≤ R a)
    (h : ∀ a, 1 < a → p₂ ≤ R a ^ Q * p₁ ^ ((a - 1) / a)) :
    -logb 2 p₁ - ⨅ a : Set.Ioi (1 : ℝ), (Q * logb 2 (R a) + lam / a) ≤ -logb 2 p₂ := by
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, by norm_num⟩⟩
  have hm : 0 < p₁ := lt_of_lt_of_le (rpow_pos_of_pos two_pos _) hp₁
  have : logb 2 p₂ - logb 2 p₁ ≤ ⨅ a : Set.Ioi (1 : ℝ), (Q * logb 2 (R a) + lam / a) :=
    le_ciInf fun a => by
      have hb := lemma11_mul hp₁ a.2 (hR a a.2) (h a a.2)
      have hRp : 0 < R a := by linarith [hR a a.2]
      have hlog := logb_le_logb_of_le (b := 2) one_lt_two hp₂ hb
      rw [logb_mul (mul_pos (pow_pos hRp _) (rpow_pos_of_pos two_pos _)).ne' hm.ne',
        logb_mul (pow_pos hRp _).ne' (rpow_pos_of_pos two_pos _).ne', logb_pow,
        logb_rpow two_pos (by norm_num)] at hlog
      linarith
  linarith

end Falcon
