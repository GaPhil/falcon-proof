import FalconProof.Renyi.Basic

/-!
# Rényi divergence for `PMF` (arbitrary, possibly infinite, support)

Game-level reasoning needs distributions with infinite support (discrete Gaussians over `ℤⁿ`)
and a chain rule along adaptive interactions. We use Mathlib's `PMF` with values in `ℝ≥0∞`.

`rsum a P Q = ∑' x, P x ^ a / Q x ^ (a - 1) ∈ [0, ∞]` is the Rényi power sum, so that
`R_a(P ‖ Q) = rsum a P Q ^ (1/(a-1))`. In `ℝ≥0∞` a failure of `sup(P) ⊆ sup(Q)` simply
makes `rsum = ∞`; no summability side conditions are needed.

`prenyi a P Q = R_a(P ‖ Q)` and `prenyiInf P Q = R_∞(P ‖ Q)` are the divergences of
Definition 8.

Main results:
* `lemma13` (multiplicativity), `lemma14` (probability preservation, orders `a` and `∞`),
  `lemma15` (data processing), `lemma15_kernel` (data processing for a randomised function),
  `lemma16` (dependent random variables, for the law `tupleLaw` of an `N`-tuple given by its
  conditional distributions), proved from its power-sum form `lemma16_rsum`.
* The forms used in the game hops, for the power sum: `rsum_map_le` (data processing),
  `prob_rpow_le_rsum` (probability preservation), `rsum_joint`.
-/

open scoped ENNReal
open Finset

noncomputable section

namespace Falcon

variable {α β ι : Type*}

/-- The Rényi power sum `∑ₓ P(x)^a / Q(x)^(a-1)`. -/
def rsum (a : ℝ) (P Q : PMF α) : ℝ≥0∞ := ∑' x, P x ^ a / Q x ^ (a - 1)

/-- `sup(P) ⊆ sup(Q)`. -/
def PAbsCont (P Q : PMF α) : Prop := ∀ x, Q x = 0 → P x = 0

/-- Rényi divergence of order `a ∈ (1, ∞)` (Definition 8), `R_a(P ‖ Q) = rsum a P Q ^ (1/(a-1))`.
It is `∞` unless `sup(P) ⊆ sup(Q)`. -/
def prenyi (a : ℝ) (P Q : PMF α) : ℝ≥0∞ := rsum a P Q ^ (1 / (a - 1))

/-- Rényi divergence of order `∞` (Definition 8), `R_∞(P ‖ Q) = max_{x ∈ sup(P)} P(x)/Q(x)`. -/
def prenyiInf (P Q : PMF α) : ℝ≥0∞ := ⨆ x ∈ P.support, P x / Q x

/-! ### Pointwise algebra -/

/-- `q · (p/q)^a = p^a / q^(a-1)` in `ℝ≥0∞`, when `q ≠ ∞` and `q = 0 → p = 0`. -/
lemma ennreal_mul_div_rpow {a : ℝ} (ha : 1 < a) {p q : ℝ≥0∞} (hq : q ≠ ⊤)
    (hpq : q = 0 → p = 0) : q * (p / q) ^ a = p ^ a / q ^ (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a - 1 := by linarith
  rcases eq_or_ne q 0 with h0 | h0
  · simp [h0, hpq h0, ENNReal.zero_rpow_of_pos ha0]
  · rw [ENNReal.div_rpow_of_nonneg _ _ ha0.le, div_eq_mul_inv, div_eq_mul_inv,
      ← ENNReal.rpow_neg, ← ENNReal.rpow_neg]
    calc q * (p ^ a * q ^ (-a)) = p ^ a * (q ^ (1 : ℝ) * q ^ (-a)) := by
          rw [ENNReal.rpow_one]; ring
      _ = p ^ a * q ^ ((1 : ℝ) + -a) := by rw [ENNReal.rpow_add _ _ h0 hq]
      _ = p ^ a * q ^ (-(a - 1)) := by congr 2; ring

/-- `q · (p/q) = p` in `ℝ≥0∞`, when `q ≠ ∞` and `q = 0 → p = 0`. -/
lemma ennreal_mul_div {p q : ℝ≥0∞} (hq : q ≠ ⊤) (hpq : q = 0 → p = 0) : q * (p / q) = p := by
  rcases eq_or_ne q 0 with h0 | h0
  · simp [h0, hpq h0]
  · exact ENNReal.mul_div_cancel h0 hq

/-! ### Fibre Hölder inequality in `ℝ≥0∞` -/

/-- Finite-sum fibre Hölder: `(∑ p)^a ≤ (∑ q)^(a-1) · ∑ p^a/q^(a-1)` on `s`, provided
`q ≠ ∞` and `q = 0 → p = 0` on `s`. -/
theorem ennreal_sum_rpow_le (s : Finset ι) {a : ℝ} (ha : 1 < a) (p q : ι → ℝ≥0∞)
    (hq : ∀ i, q i ≠ ⊤) (hpq : ∀ i, q i = 0 → p i = 0) :
    (∑ i ∈ s, p i) ^ a ≤ (∑ i ∈ s, q i) ^ (a - 1) * ∑ i ∈ s, p i ^ a / q i ^ (a - 1) := by
  have ha0 : 0 < a := by linarith
  have hH := ENNReal.inner_le_weight_mul_Lp_of_nonneg s ha.le q (fun i => p i / q i)
  simp only [fun i => ennreal_mul_div (hq i) (hpq i),
    fun i => ennreal_mul_div_rpow ha (hq i) (hpq i)] at hH
  calc (∑ i ∈ s, p i) ^ a
      ≤ ((∑ i ∈ s, q i) ^ (1 - a⁻¹) * (∑ i ∈ s, p i ^ a / q i ^ (a - 1)) ^ a⁻¹) ^ a :=
        ENNReal.rpow_le_rpow hH ha0.le
    _ = (∑ i ∈ s, q i) ^ (a - 1) * ∑ i ∈ s, p i ^ a / q i ^ (a - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          inv_mul_cancel₀ ha0.ne', ENNReal.rpow_one]
        congr 2
        field_simp

/-- Infinite-sum fibre Hölder: `(∑' p)^a ≤ (∑' q)^(a-1) · ∑' p^a/q^(a-1)`. -/
theorem ennreal_tsum_rpow_le {a : ℝ} (ha : 1 < a) (p q : ι → ℝ≥0∞) (hq : ∀ i, q i ≠ ⊤)
    (hpq : ∀ i, q i = 0 → p i = 0) :
    (∑' i, p i) ^ a ≤ (∑' i, q i) ^ (a - 1) * ∑' i, p i ^ a / q i ^ (a - 1) := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 ≤ a - 1 := by linarith
  set C := (∑' i, q i) ^ (a - 1) * ∑' i, p i ^ a / q i ^ (a - 1)
  suffices h : ∑' i, p i ≤ C ^ a⁻¹ by
    calc (∑' i, p i) ^ a ≤ (C ^ a⁻¹) ^ a := ENNReal.rpow_le_rpow h ha0.le
      _ = C := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ ha0.ne', ENNReal.rpow_one]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hs := ennreal_sum_rpow_le s ha p q hq hpq
  have hmono : (∑ i ∈ s, q i) ^ (a - 1) * ∑ i ∈ s, p i ^ a / q i ^ (a - 1) ≤ C :=
    mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum s) ha1) (ENNReal.sum_le_tsum s)
  calc ∑ i ∈ s, p i = ((∑ i ∈ s, p i) ^ a) ^ a⁻¹ := (ENNReal.rpow_rpow_inv ha0.ne' _).symm
    _ ≤ C ^ a⁻¹ := ENNReal.rpow_le_rpow (hs.trans hmono) (inv_nonneg.2 ha0.le)

/-! ### Basic facts about `rsum` -/

/-- If `rsum` is finite then `sup(P) ⊆ sup(Q)`. -/
lemma PAbsCont.of_rsum_ne_top {a : ℝ} (ha : 1 < a) {P Q : PMF α} (h : rsum a P Q ≠ ⊤) :
    PAbsCont P Q := by
  intro x hx
  by_contra hP
  apply h
  refine ENNReal.tsum_eq_top_of_eq_top ⟨x, ?_⟩
  rw [hx, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.div_zero]
  exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hP) (P.apply_ne_top x)).ne'

/-- `rsum a P P = 1`. -/
lemma rsum_same {a : ℝ} (ha : 1 < a) (P : PMF α) : rsum a P P = 1 := by
  rw [rsum, ← P.tsum_coe]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (P x) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < a)]
  · rw [← ENNReal.rpow_sub _ _ h0 (P.apply_ne_top x)]
    simp

/-- `R_a(P ‖ Q) ≤ r` gives `rsum a P Q ≤ r^(a-1)`. -/
lemma rsum_le_of_prenyi_le {a : ℝ} (ha : 1 < a) {P Q : PMF α} {r : ℝ≥0∞}
    (h : prenyi a P Q ≤ r) : rsum a P Q ≤ r ^ (a - 1) := by
  have ha1 : 0 < a - 1 := by linarith
  calc rsum a P Q = prenyi a P Q ^ (a - 1) := by
        rw [prenyi, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ha1.ne', ENNReal.rpow_one]
    _ ≤ r ^ (a - 1) := ENNReal.rpow_le_rpow h ha1.le

/-- `p^c / q^(c-1) = p · (p/q)^(c-1)` in `ℝ≥0∞`, for `c > 1` and `p ≠ ∞`. -/
lemma rpow_div_rpow_eq_mul {c : ℝ} (hc : 1 < c) {p q : ℝ≥0∞} (hp : p ≠ ⊤) :
    p ^ c / q ^ (c - 1) = p * (p / q) ^ (c - 1) := by
  have hc1 : 0 < c - 1 := by linarith
  rw [ENNReal.div_rpow_of_nonneg _ _ hc1.le, ← mul_div_assoc]
  rcases eq_or_ne p 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < c)]
  · rw [show c = 1 + (c - 1) by ring, ENNReal.rpow_add _ _ h0 hp, ENNReal.rpow_one,
      add_sub_cancel_left]

/-- **Monotonicity of the Rényi divergence in the order**: `R_a(P ‖ Q) ≤ R_b(P ‖ Q)` for
`1 < a ≤ b`. This is the standard fact used implicitly in the proof of Corollary 3, where the
minimum over `a > 1` of Lemma 11 is replaced by the minimum over `a ≥ 2`, the orders of
Corollary 1. The proof is Hölder's inequality with the weights `P(x)` and the exponent
`(b-1)/(a-1) ≥ 1`, applied to `(P(x)/Q(x))^(a-1)`. -/
theorem prenyi_mono {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (P Q : PMF α) :
    prenyi a P Q ≤ prenyi b P Q := by
  have ha1 : 0 < a - 1 := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hp : 1 ≤ (b - 1) / (a - 1) := (one_le_div ha1).2 (by linarith)
  have hf : ∀ x, ((P x / Q x) ^ (a - 1)) ^ ((b - 1) / (a - 1)) = (P x / Q x) ^ (b - 1) :=
    fun x => by rw [← ENNReal.rpow_mul]; congr 1; field_simp
  have hr : ∀ c, 1 < c → rsum c P Q = ∑' x, P x * (P x / Q x) ^ (c - 1) := fun c hc =>
    tsum_congr fun x => rpow_div_rpow_eq_mul hc (P.apply_ne_top x)
  -- Hölder: `∑ P · f ≤ (∑ P)^(1 - 1/p) · (∑ P · f^p)^(1/p)` with `∑ P ≤ 1`
  have h1 : rsum a P Q ≤ rsum b P Q ^ ((b - 1) / (a - 1))⁻¹ := by
    rw [hr a ha, hr b (by linarith), ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine (ENNReal.inner_le_weight_mul_Lp_of_nonneg s hp _ _).trans ?_
    simp only [hf]
    calc (∑ x ∈ s, P x) ^ (1 - ((b - 1) / (a - 1))⁻¹) *
          (∑ x ∈ s, P x * (P x / Q x) ^ (b - 1)) ^ ((b - 1) / (a - 1))⁻¹
        ≤ 1 * (∑' x, P x * (P x / Q x) ^ (b - 1)) ^ ((b - 1) / (a - 1))⁻¹ := by
          gcongr
          · exact ENNReal.rpow_le_one (P.tsum_coe ▸ ENNReal.sum_le_tsum s)
              (sub_nonneg.2 (inv_le_one_of_one_le₀ hp))
          · exact ENNReal.sum_le_tsum s
      _ = _ := one_mul _
  calc prenyi a P Q ≤ (rsum b P Q ^ ((b - 1) / (a - 1))⁻¹) ^ (1 / (a - 1)) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = prenyi b P Q := by
        rw [prenyi, ← ENNReal.rpow_mul]; congr 1; field_simp

/-! ### Lemma 14: probability preservation -/

/-- **Lemma 14 (probability preservation)**, `PMF` version:
`P(E)^a ≤ rsum a P Q · Q(E)^(a-1)`, for `sup(P) ⊆ sup(Q)`. -/
theorem prob_rpow_le_rsum {a : ℝ} (ha : 1 < a) {P Q : PMF α} (h : PAbsCont P Q) (E : Set α) :
    P.toOuterMeasure E ^ a ≤ rsum a P Q * Q.toOuterMeasure E ^ (a - 1) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, mul_comm]
  refine (ennreal_tsum_rpow_le ha (E.indicator P) (E.indicator Q) (fun x => ?_)
    (fun x hx => ?_)).trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _)
  · by_cases hx : x ∈ E <;> simp [hx, Q.apply_ne_top]
  · by_cases hxE : x ∈ E <;> simp_all [h x]
  · by_cases hxE : x ∈ E
    · simp [hxE]
    · simp [hxE, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < a)]

/-- **Lemma 14 (probability preservation, [LSS14, Lem. 4.1]).** Let `a ∈ (1, ∞)` and
`E ⊆ sup(Q)` an arbitrary event. Then `Q(E) ≥ P(E)^(a/(a-1)) / R_a(P ‖ Q)` and
`Q(E) ≥ P(E) / R_∞(P ‖ Q)`. The hypothesis `sup(P) ⊆ sup(Q)` is part of Definition 8; the
proof does not use `E ⊆ sup(Q)`. -/
theorem lemma14 {a : ℝ} (ha : 1 < a) {P Q : PMF α} (h : PAbsCont P Q) (E : Set α)
    (_hE : E ⊆ Q.support) :
    P.toOuterMeasure E ^ (a / (a - 1)) / prenyi a P Q ≤ Q.toOuterMeasure E ∧
      P.toOuterMeasure E / prenyiInf P Q ≤ Q.toOuterMeasure E := by
  have ha1 : 0 < a - 1 := by linarith
  constructor
  · refine ENNReal.div_le_of_le_mul ?_
    have h1 := ENNReal.rpow_le_rpow (prob_rpow_le_rsum ha h E) (one_div_nonneg.2 ha1.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 ha1.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel ha1.ne', ENNReal.rpow_one, ← div_eq_mul_one_div]
      at h1
    rw [mul_comm]
    exact h1
  · refine ENNReal.div_le_of_le_mul ?_
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx]
      by_cases hPx : P x = 0
      · rw [hPx]; exact zero_le
      have hQx : Q x ≠ 0 := fun h0 => hPx (h x h0)
      calc P x = P x / Q x * Q x := (ENNReal.div_mul_cancel hQx (Q.apply_ne_top x)).symm
        _ ≤ prenyiInf P Q * Q x := by
          gcongr
          exact le_iSup₂ (f := fun x (_ : x ∈ P.support) => P x / Q x) x
            ((PMF.mem_support_iff _ _).2 hPx)
        _ = Q x * prenyiInf P Q := mul_comm _ _
    · simp [Set.indicator_of_notMem hx]

/-! ### Lemma 15: data processing -/

/-- **Lemma 15 (data processing inequality)**, `PMF` version. -/
theorem rsum_map_le {a : ℝ} (ha : 1 < a) (f : α → β) (P Q : PMF α) :
    rsum a (P.map f) (Q.map f) ≤ rsum a P Q := by
  classical
  have ha0 : 0 < a := by linarith
  by_cases hac : PAbsCont P Q
  swap
  · have : rsum a P Q = ⊤ := by
      by_contra hne
      exact hac (PAbsCont.of_rsum_ne_top ha hne)
    rw [this]; exact le_top
  -- regroup `rsum a P Q` along the fibres of `f`
  have hsplit : rsum a P Q =
      ∑' y, ∑' x, if y = f x then P x ^ a / Q x ^ (a - 1) else 0 := by
    rw [rsum, ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [tsum_ite_eq]
  rw [hsplit, rsum]
  refine ENNReal.tsum_le_tsum fun y => ?_
  have hfib := ennreal_tsum_rpow_le ha (fun x => if y = f x then P x else 0)
    (fun x => if y = f x then Q x else 0) (fun x => by split_ifs <;> simp [Q.apply_ne_top])
    (fun x hx => by split_ifs at hx ⊢ <;> simp_all [hac x])
  simp only [PMF.map_apply]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm]
  refine hfib.trans (mul_le_mul_right (ENNReal.tsum_le_tsum fun x => ?_) _)
  split_ifs <;> simp [ENNReal.zero_rpow_of_pos ha0]

/-- **Lemma 15 (data processing inequality, [vEH14, Thm. 9]).** For `a ∈ (1, ∞)` and any
function `f`, `R_a(P^f ‖ Q^f) ≤ R_a(P ‖ Q)`. -/
theorem lemma15 {a : ℝ} (ha : 1 < a) (f : α → β) (P Q : PMF α) :
    prenyi a (P.map f) (Q.map f) ≤ prenyi a P Q :=
  ENNReal.rpow_le_rpow (rsum_map_le ha f P Q) (one_div_nonneg.2 (by linarith))

/-- Relabelling both distributions by a bijection `e` does not change `R_a`. -/
lemma prenyi_congr_equiv {a : ℝ} (e : α ≃ β) (P Q : PMF α) (P' Q' : PMF β)
    (hP : ∀ x, P' (e x) = P x) (hQ : ∀ x, Q' (e x) = Q x) : prenyi a P' Q' = prenyi a P Q := by
  rw [prenyi, prenyi, rsum, rsum, ← e.tsum_eq]
  simp only [hP, hQ]

/-! ### Chain rule for `bind` (Lemma 16) -/

/-- Joint distribution of `(X, Y)` with `X ← P`, `Y ← f X`. -/
def pjoint (P : PMF α) (f : α → PMF β) : PMF (α × β) :=
  P.bind fun x => (f x).map (Prod.mk x)

lemma pjoint_apply (P : PMF α) (f : α → PMF β) (x : α) (y : β) :
    pjoint P f (x, y) = P x * f x y := by
  classical
  rw [pjoint, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro y' hy'; simp [Ne.symm hy']
  · intro x' hx'
    rw [PMF.map_apply]
    simp [Ne.symm hx']

lemma pjoint_map_snd (P : PMF α) (f : α → PMF β) : (pjoint P f).map Prod.snd = P.bind f := by
  rw [pjoint, PMF.map_bind]
  congr 1; ext x : 1
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Exact chain rule for joint distributions:
`rsum (P ⋉ f) (Q ⋉ g) = ∑ₓ P(x)^a/Q(x)^(a-1) · rsum (f x) (g x)`. -/
theorem rsum_joint {a : ℝ} (ha : 1 < a) (P Q : PMF α) (f g : α → PMF β) :
    rsum a (pjoint P f) (pjoint Q g) =
      ∑' x, P x ^ a / Q x ^ (a - 1) * rsum a (f x) (g x) := by
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 0 ≤ a - 1 := by linarith
  rw [rsum, ENNReal.tsum_prod']
  refine tsum_congr fun x => ?_
  rw [rsum, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  simp only [pjoint_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha0, ENNReal.mul_rpow_of_nonneg _ _ ha1, div_eq_mul_inv,
    div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha1 ((g x).apply_ne_top y)))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg ha1 (Q.apply_ne_top x)))]
  ring

/-- **Lemma 13 (multiplicativity, [LSS14, Lem. 4.1]).** Let `a ∈ (1, ∞)` and let `P`, `Q` be
distributions of a pair `(Y₁, Y₂)` with marginals `P₁, Q₁` and `P₂, Q₂`. If `Y₁` and `Y₂` are
independent (under `P` and under `Q`), then `R_a(P ‖ Q) = R_a(P₁ ‖ Q₁) · R_a(P₂ ‖ Q₂)`. -/
theorem lemma13 {a : ℝ} (ha : 1 < a) (P Q : PMF (α × β))
    (hP : ∀ x y, P (x, y) = P.map Prod.fst x * P.map Prod.snd y)
    (hQ : ∀ x y, Q (x, y) = Q.map Prod.fst x * Q.map Prod.snd y) :
    prenyi a P Q = prenyi a (P.map Prod.fst) (Q.map Prod.fst) *
      prenyi a (P.map Prod.snd) (Q.map Prod.snd) := by
  have hPj : P = pjoint (P.map Prod.fst) fun _ => P.map Prod.snd :=
    PMF.ext fun z => by rw [pjoint_apply, hP]
  have hQj : Q = pjoint (Q.map Prod.fst) fun _ => Q.map Prod.snd :=
    PMF.ext fun z => by rw [pjoint_apply, hQ]
  have hr : rsum a P Q = rsum a (P.map Prod.fst) (Q.map Prod.fst) *
      rsum a (P.map Prod.snd) (Q.map Prod.snd) := by
    conv_lhs => rw [hPj, hQj]
    rw [rsum_joint ha, ENNReal.tsum_mul_right]
    rfl
  rw [prenyi, hr, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 (by linarith)), prenyi,
    prenyi]

/-! ### Lemma 15 for a randomised function -/

/-- **Lemma 15 for a randomised function `Φ`**: `R_a(P^Φ ‖ Q^Φ)^{a-1} ≤ R_a(P ‖ Q)^{a-1}`, where
`P^Φ` is the law of `Φ(x)` for `x ← P`. From `lemma15` for the projection `(x, y) ↦ y` of the
pair `(x, y)`, `y ← Φ(x)`: the second variable has the same conditional law `Φ(x)` under both
distributions, so the pair has the divergence of `P` and `Q` (`rsum_joint`). -/
theorem lemma15_kernel {γ : Type*} {a : ℝ} (ha : 1 < a) (P Q : PMF α) (Φ : α → PMF γ) :
    rsum a (P.bind Φ) (Q.bind Φ) ≤ rsum a P Q := by
  have hjoint : rsum a (pjoint P Φ) (pjoint Q Φ) = rsum a P Q := by
    rw [rsum_joint ha]
    simp only [rsum_same ha, mul_one]
    rfl
  rw [← pjoint_map_snd, ← pjoint_map_snd, ← hjoint]
  have h := rsum_le_of_prenyi_le ha (lemma15 ha Prod.snd (pjoint P Φ) (pjoint Q Φ))
  have ha1 : (a - 1) ≠ 0 := by linarith
  rwa [prenyi, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ ha1, ENNReal.rpow_one] at h

/-! ### Lemma 16: Rényi divergence for dependent random variables -/

section Lemma16

variable {X : ℕ → Type}

/-- Prefixes `X_{<n} = (X_0, …, X_{n-1})` of a tuple of random variables with `X_i ∈ X i`. -/
def PreTuple (X : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => PreTuple X n × X n

/-- The law of `(X_0, …, X_{n-1})` when each `X_i` is sampled from its conditional distribution
`P i X_{<i}` given the preceding variables. -/
def tupleLaw (P : (i : ℕ) → PreTuple X i → PMF (X i)) : (n : ℕ) → PMF (PreTuple X n)
  | 0 => PMF.pure ()
  | n + 1 => pjoint (tupleLaw P n) (P n)

/-- **Proof of Lemma 16, for the power sums.** If for every `i < N` and every `i`-tuple `X_{<i}`
in the support of `Q̄` restricted to its first `i` variables,
`R_a(P_{i ∣ X_{<i}} ‖ Q_{i ∣ X_{<i}})^{a-1} ≤ r_i` with `r_i ≥ 1`, then
`R_a(P̄ ‖ Q̄)^{a-1} ≤ ∏_{i<N} r_i` (`rsum_joint`, by induction on `N`). -/
theorem lemma16_rsum {a : ℝ} (ha : 1 < a) (P Q : (i : ℕ) → PreTuple X i → PMF (X i))
    (r : ℕ → ℝ≥0∞) (N : ℕ) (hr : ∀ i < N, 1 ≤ r i)
    (h : ∀ i < N, ∀ x, tupleLaw Q i x ≠ 0 → rsum a (P i x) (Q i x) ≤ r i) :
    rsum a (tupleLaw P N) (tupleLaw Q N) ≤ ∏ i ∈ Finset.range N, r i := by
  induction N with
  | zero => simp [tupleLaw, rsum_same ha]
  | succ N ih =>
    have ha0 : (0 : ℝ) < a := by linarith
    have ha1 : (0 : ℝ) < a - 1 := by linarith
    rw [show rsum a (tupleLaw P (N + 1)) (tupleLaw Q (N + 1)) = _ from
      rsum_joint ha (tupleLaw P N) (tupleLaw Q N) (P N) (Q N), Finset.prod_range_succ]
    calc ∑' x, tupleLaw P N x ^ a / tupleLaw Q N x ^ (a - 1) * rsum a (P N x) (Q N x)
        ≤ ∑' x, tupleLaw P N x ^ a / tupleLaw Q N x ^ (a - 1) * r N := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          by_cases hQ : tupleLaw Q N x = 0
          · by_cases hP : tupleLaw P N x = 0
            · simp [hP, ENNReal.zero_rpow_of_pos ha0]
            · have hr0 : r N ≠ 0 := (lt_of_lt_of_le zero_lt_one (hr N (by omega))).ne'
              rw [hQ, ENNReal.zero_rpow_of_pos ha1,
                ENNReal.div_zero (ENNReal.rpow_pos (pos_iff_ne_zero.2 hP)
                  (PMF.apply_ne_top _ _)).ne', ENNReal.top_mul hr0]
              exact le_top
          · exact mul_le_mul_right (h N (by omega) x hQ) _
      _ = rsum a (tupleLaw P N) (tupleLaw Q N) * r N := by rw [rsum, ENNReal.tsum_mul_right]
      _ ≤ (∏ i ∈ Finset.range N, r i) * r N :=
          mul_le_mul_left (ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)) _

/-- **Lemma 16 (Rényi divergence for dependent random variables, [HPRR20, Prop. 4]).** Let
`P̄` and `Q̄` be the laws of an `N`-tuple `(X_i)_{i<N}` with conditional distributions
`P i X_{<i}` and `Q i X_{<i}`, and let `a > 1`. Suppose that for every `i < N` there is a constant
`r_{a,i} ≥ 1` such that for every `i`-tuple `X_{<i}` in the support of `Q̄` restricted to its
first `i` variables, `R_a(P_{i ∣ X_{<i}} ‖ Q_{i ∣ X_{<i}}) ≤ r_{a,i}`. Then
`R_a(P̄ ‖ Q̄) ≤ ∏_{i<N} r_{a,i}`. -/
theorem lemma16 {a : ℝ} (ha : 1 < a) (P Q : (i : ℕ) → PreTuple X i → PMF (X i))
    (r : ℕ → ℝ≥0∞) (N : ℕ) (hr : ∀ i < N, 1 ≤ r i)
    (h : ∀ i < N, ∀ x, tupleLaw Q i x ≠ 0 → prenyi a (P i x) (Q i x) ≤ r i) :
    prenyi a (tupleLaw P N) (tupleLaw Q N) ≤ ∏ i ∈ Finset.range N, r i := by
  have ha1 : 0 < a - 1 := by linarith
  -- the bounds on `R_a` as bounds on the power sums `R_a^{a-1}`
  have hs := lemma16_rsum ha P Q (fun i => r i ^ (a - 1)) N
    (fun i hi => ENNReal.one_le_rpow (hr i hi) ha1)
    (fun i hi x hx => rsum_le_of_prenyi_le ha (h i hi x hx))
  rw [ENNReal.prod_rpow_of_nonneg ha1.le] at hs
  have := ENNReal.rpow_le_rpow hs (one_div_nonneg.2 ha1.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel ha1.ne', ENNReal.rpow_one] at this

end Lemma16

end Falcon
