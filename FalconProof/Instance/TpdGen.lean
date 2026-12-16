import FalconProof.Instance.Theorems

/-!
# The trapdoor generator `TpdGen` and a proof of Lemma 3

Lemma 3 of the paper ([HPS98, Pre15]) states that `TpdGen(α, q)` returns `h ∈ R_q \ {0}` and a
trapdoor `(f, g, F, G) ∈ R⁴` such that `B_h` and `B_{f,g}` are bases of the same lattice and
`‖B_{f,g}‖_GS ≤ α√q`. The paper does not give `TpdGen` as an algorithm. Here it is defined as a
`PMF` (`tpdGen`) following the key generation of Falcon:

1. sample the coefficient vector of `(f, g)` from `D_{ℤ^{2n}, σ}` (`fgDist`);
2. accept `(f, g)` if `f` is invertible modulo `q`, `g ≠ 0` modulo `q`, and some `(F, G) ∈ R²`
   satisfies `f·G − g·F = q` and `‖B_{f,g}‖_GS ≤ α√q` (`TpdOk`); otherwise sample again;
3. output the trapdoor `(f, g, F, G)` for one such `(F, G)` (`Classical.choose`, in place of the
   algorithm NTRUSolve) and `h = g·f⁻¹ mod q` (`tpdOut`).

Step 2 is the conditional distribution of `(f, g)` on the accepting set (`PMF.filter`), which is
the output distribution of the rejection loop when the accepting set has positive mass. Two
differences from Falcon's key generation: the acceptance condition asks for some `(F, G)` with the
Gram–Schmidt bound, where Falcon computes the bound from `(f, g)` alone (the bound does not depend
on the solution `(F, G)`, which is not proved here), and it omits Falcon's separate bound on
`‖(f, g)‖₂`.

* `lemma3_of_ntru`: `f` invertible modulo `q`, `h·f = g` modulo `q` and `f·G − g·F = q` give
  `L(B_h) = L(B_{f,g})`.
* `tpdGen_key`, `tpdOut_lemma3`: when the accepting set is nonempty, every key of `tpdGen`
  satisfies Lemma 3 (the conjuncts of `TpdGenLemma3`) and `h ≠ 0`.
* `tpdOk_witness`: for `q = 12289` and every `α ≥ 1`, `(f, g) = (25, 108)` is accepted, with
  `(F, G) = (-108, 25)`: `25² + 108² = 12289`, and both columns of `B_{f,g}` have `ℓ₂` norm `√q`.
* `falconTpdGen k`: `tpdGen` for `q = 12289`, `α = 1.17` and `σ = 1.17·√(q/(2n))`;
  `falconTpdGen_lemma3` proves `TpdGenLemma3 k (falconTpdGen k) id` with no hypothesis.

The theorems of `Instance/Table3.lean` and `Instance/Theorems.lean` for this key generator, with
`hL3` discharged, are at the end of the file.
-/

open Real

noncomputable section

namespace Falcon

/-! ### Lemma 3 from the NTRU equation -/

section NTRUEq

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

omit [Fact (1 < q)] in
/-- `q` is not a zero divisor of `R = ℤ[X]/(Xⁿ + 1)`. -/
lemma eq_zero_of_q_mul {x : Rz n} (hx : (q : Rz n) * x = 0) : x = 0 := by
  apply (coeffZ n).injective
  funext i
  have h := congrArg (fun y => coeffZ n y i) hx
  rw [show (q : Rz n) * x = ((q : ℤ) • x) by rw [zsmul_eq_mul, Int.cast_natCast]] at h
  simp only [map_zsmul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply, mul_eq_zero,
    Nat.cast_eq_zero, NeZero.ne q, false_or] at h
  simpa using h

/-- **Lemma 3 from the NTRU equation.** If `f` is invertible modulo `q`, `h·f = g` modulo `q` and
`f·G − g·F = q`, then `B_h` and `B_{f,g}` are bases of the same lattice. -/
theorem lemma3_of_ntru (h f g F G : Rz n) (hf : IsUnit (redq n q f))
    (hh : redq n q h * redq n q f = redq n q g) (hdet : f * G - g * F = (q : Rz n)) :
    Lemma3 n q h f g F G := by
  have hq : redq n q (q : Rz n) = 0 := by rw [map_natCast, q_eq_zero]
  have hdq : redq n q f * redq n q G - redq n q g * redq n q F = 0 := by
    have := congrArg (redq n q) hdet
    rwa [map_sub, map_mul, map_mul, hq] at this
  have hg : redq n q g - redq n q f * redq n q h = 0 := by rw [← hh]; ring
  have hG : redq n q G - redq n q F * redq n q h = 0 := by
    apply hf.mul_left_cancel
    linear_combination hdq - redq n q F * hh
  unfold Lemma3
  rw [latticeOf_Bh]
  ext w
  simp only [Set.mem_ofPred_eq, latticeOf, Set.mem_range]
  constructor
  · intro hw
    obtain ⟨b0, hb0⟩ := (redq_eq_zero_iff n q (-F * w 0 - G * w 1)).1 (by
      simp only [map_sub, map_mul, map_neg]
      linear_combination (-redq n q F) * hw - redq n q (w 1) * hG)
    obtain ⟨b1, hb1⟩ := (redq_eq_zero_iff n q (f * w 0 + g * w 1)).1 (by
      simp only [map_add, map_mul]
      linear_combination redq n q f * hw + redq n q (w 1) * hg)
    refine ⟨![b0, b1], ?_⟩
    funext i
    fin_cases i
    · simp only [Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one]
      have : (q : Rz n) * (g * b0 + G * b1 - w 0) = 0 := by
        linear_combination -g * hb0 - G * hb1 + w 0 * hdet
      exact sub_eq_zero.1 (eq_zero_of_q_mul n q this)
    · simp only [Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_mul]
      have : (q : Rz n) * (-(f * b0) + -(F * b1) - w 1) = 0 := by
        linear_combination f * hb0 + F * hb1 + w 1 * hdet
      exact sub_eq_zero.1 (eq_zero_of_q_mul n q this)
  · rintro ⟨z, rfl⟩
    simp only [Bfg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, map_add, map_mul, map_neg]
    linear_combination redq n q (z 0) * hg + redq n q (z 1) * hG

end NTRUEq

/-! ### The definition of `TpdGen` -/

section Def

variable (k : ℕ) (q : ℕ) [NeZero q] [Fact (1 < q)]

/-- A trapdoor `(f, g, F, G) ∈ R⁴` for `n = 2^k`. -/
abbrev Trapdoor (k : ℕ) : Type := Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k) × Rz (2 ^ k)

/-- The pair `(f, g) ∈ R²` with coefficient vector `v ∈ ℤⁿ ⊕ ℤⁿ`. -/
def fgOf (v : Fin (2 ^ k) ⊕ Fin (2 ^ k) → ℤ) : Rz (2 ^ k) × Rz (2 ^ k) :=
  ((coeffZ (2 ^ k)).symm (v ∘ Sum.inl), (coeffZ (2 ^ k)).symm (v ∘ Sum.inr))

/-- The law of `(f, g)` when its coefficient vector is sampled from `D_{ℤ^{2n}, σ}`. -/
def fgDist {σ : ℝ} (hσ : 0 < σ) : PMF (Rz (2 ^ k) × Rz (2 ^ k)) := (gaussPMF hσ).map (fgOf k)

lemma mem_support_fgDist {σ : ℝ} (hσ : 0 < σ) (fg : Rz (2 ^ k) × Rz (2 ^ k)) :
    fg ∈ (fgDist k hσ).support := by
  rw [fgDist, PMF.mem_support_map_iff]
  refine ⟨Sum.elim (coeffZ (2 ^ k) fg.1) (coeffZ (2 ^ k) fg.2), ?_, ?_⟩
  · rw [PMF.mem_support_iff, gaussPMF_apply]
    exact (ENNReal.ofReal_pos.2 (div_pos (rho_pos σ _) (tsum_rho_pos hσ))).ne'
  · simp [fgOf, Function.comp_def]

/-- The acceptance condition of `TpdGen(α, q)` on `(f, g)`: `f` is invertible modulo `q`,
`g ≠ 0` modulo `q`, and some `(F, G)` satisfies `f·G − g·F = q` and `‖B_{f,g}‖_GS ≤ α√q`. -/
def TpdOk (α : ℝ) (fg : Rz (2 ^ k) × Rz (2 ^ k)) : Prop :=
  IsUnit (redq (2 ^ k) q fg.1) ∧ redq (2 ^ k) q fg.2 ≠ 0 ∧
    ∃ FG : Rz (2 ^ k) × Rz (2 ^ k), fg.1 * FG.2 - fg.2 * FG.1 = (q : Rz (2 ^ k)) ∧
      Lemma3GS k q α (fg.1, fg.2, FG.1, FG.2)

open Classical in
/-- The output of `TpdGen` on an accepted `(f, g)`: the trapdoor `(f, g, F, G)` for a chosen
solution `(F, G)` of the acceptance condition, and `h = g·f⁻¹ mod q`. -/
def tpdOut (α : ℝ) (fg : Rz (2 ^ k) × Rz (2 ^ k)) : Trapdoor k × Rq (2 ^ k) q :=
  if h : TpdOk k q α fg then
    ((fg.1, fg.2, (Classical.choose h.2.2).1, (Classical.choose h.2.2).2),
      redq (2 ^ k) q fg.2 * Ring.inverse (redq (2 ^ k) q fg.1))
  else ((fg.1, fg.2, 0, 0), 0)

open Classical in
/-- **`TpdGen(α, q)`.** Sample `(f, g)` from `fgDist σ`, condition on `TpdOk` (the rejection loop)
and output `tpdOut`. If no `(f, g)` is accepted the loop does not terminate; the definition then
returns a fixed value, and `tpdOk_witness` shows that this case does not occur for `q = 12289`. -/
def tpdGen (α : ℝ) {σ : ℝ} (hσ : 0 < σ) : PMF (Trapdoor k × Rq (2 ^ k) q) :=
  if hne : ∃ fg, TpdOk k q α fg then
    ((fgDist k hσ).filter {fg | TpdOk k q α fg}
      (by obtain ⟨fg, hfg⟩ := hne; exact ⟨fg, hfg, mem_support_fgDist k hσ fg⟩)).map
      (tpdOut k q α)
  else PMF.pure (tpdOut k q α (1, 0))

omit [NeZero q] [Fact (1 < q)] in
/-- Every key of `tpdGen` is `tpdOut` of an accepted `(f, g)`. -/
lemma tpdGen_key {α σ : ℝ} (hσ : 0 < σ) (hne : ∃ fg, TpdOk k q α fg)
    (key : Trapdoor k × Rq (2 ^ k) q) (hk : tpdGen k q α hσ key ≠ 0) :
    ∃ fg, TpdOk k q α fg ∧ tpdOut k q α fg = key := by
  simp only [tpdGen, hne, ↓reduceDIte] at hk
  rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hk
  obtain ⟨fg, hfg, rfl⟩ := hk
  rw [PMF.mem_support_filter_iff] at hfg
  exact ⟨fg, hfg.1, rfl⟩

/-- **Lemma 3 for an accepted `(f, g)`.** `B_h` and `B_{f,g}` are bases of the same lattice,
`‖B_{f,g}‖_GS ≤ α√q`, `f·G − g·F = q` and `h ≠ 0`. -/
theorem tpdOut_lemma3 {α : ℝ} (fg : Rz (2 ^ k) × Rz (2 ^ k)) (hok : TpdOk k q α fg) :
    Lemma3 (2 ^ k) q (liftRz (2 ^ k) q (tpdOut k q α fg).2) (tpdOut k q α fg).1.1
        (tpdOut k q α fg).1.2.1 (tpdOut k q α fg).1.2.2.1 (tpdOut k q α fg).1.2.2.2 ∧
      Lemma3GS k q α (tpdOut k q α fg).1 ∧
      (tpdOut k q α fg).1.1 * (tpdOut k q α fg).1.2.2.2 -
          (tpdOut k q α fg).1.2.1 * (tpdOut k q α fg).1.2.2.1 = ((q : ℕ) : Rz (2 ^ k)) ∧
      (tpdOut k q α fg).2 ≠ 0 := by
  have hc := Classical.choose_spec hok.2.2
  simp only [tpdOut, hok, ↓reduceDIte]
  refine ⟨lemma3_of_ntru (2 ^ k) q _ _ _ _ _ hok.1 ?_ hc.1, hc.2, hc.1, ?_⟩
  · rw [redq_liftRz, Ring.inverse_mul_cancel_right _ _ hok.1]
  · intro h0
    apply hok.2.1
    have := congrArg (· * redq (2 ^ k) q fg.1) h0
    simpa [Ring.inverse_mul_cancel_right _ _ hok.1] using this

end Def

/-! ### Lemma 3 for `TpdGen` with `q = 12289` -/

section Falcon12289

variable (k : ℕ)

/-- `‖x‖₂² = ∑ᵢ xᵢ²` for the cast of an integer vector. -/
lemma norm_toLp_zcast_sq {ι : Type} [Fintype ι] (v : ι → ℤ) :
    ‖(WithLp.toLp 2 (zcast v) : EuclideanSpace ℝ ι)‖ ^ 2 = ∑ i, ((v i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [zcast]

/-- The coefficients of `a·Xʲ` for `a ∈ ℤ`. -/
lemma coeffZ_intCast_mul_pow (a : ℤ) (j : Fin (2 ^ k)) :
    coeffZ (2 ^ k) ((a : Rz (2 ^ k)) * AdjoinRoot.root _ ^ (j : ℕ)) =
      fun i => if j = i then a else 0 := by
  rw [← zsmul_eq_mul, map_zsmul, ← coeffBasis_apply_pow]
  funext i
  rw [Pi.smul_apply, coeffZ, Module.Basis.equivFun_self]
  simp

lemma coeffZ_ofNat_mul_pow (m : ℕ) [m.AtLeastTwo] (j : Fin (2 ^ k)) :
    coeffZ (2 ^ k) ((no_index (OfNat.ofNat m : Rz (2 ^ k))) * AdjoinRoot.root _ ^ (j : ℕ)) =
      fun i => if j = i then (OfNat.ofNat m : ℤ) else 0 := by
  simpa using coeffZ_intCast_mul_pow k (OfNat.ofNat m) j

/-- The witness trapdoor `(f, g, F, G) = (25, 108, -108, 25)`. -/
def witT : Trapdoor k :=
  (((25 : ℤ) : Rz (2 ^ k)), ((108 : ℤ) : Rz (2 ^ k)), -((108 : ℤ) : Rz (2 ^ k)),
    ((25 : ℤ) : Rz (2 ^ k)))

/-- Every column of `B_{f,g}` for the witness has `ℓ₂` norm `√12289`. -/
lemma norm_natCol_witT (col : Fin (2 ^ (k + 1))) :
    ‖natCol (castB (truBasis k (witT k))) col‖ = √(12289 : ℝ) := by
  obtain ⟨⟨c, j⟩, rfl⟩ := (pc k).surjective col
  rw [← (toSum (2 ^ k)).norm_map, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  have e : toSum (2 ^ k) (natCol (castB (truBasis k (witT k))) (pc k (c, j))) =
      WithLp.toLp 2 (zcast (colV k (witT k) c j)) := by
    rw [← toSum_natCol]
  rw [e, norm_toLp_zcast_sq, Fintype.sum_sum_type]
  fin_cases c <;>
  · norm_num [colV, witT, Bfg, coeffV, Matrix.mulVec, dotProduct, Pi.single_apply,
      coeffZ_ofNat_mul_pow, apply_ite, ite_pow, Finset.sum_ite_eq]

/-- **The accepting set of `TpdGen(α, 12289)` is nonempty for `α ≥ 1`.** `(f, g) = (25, 108)`
is accepted with `(F, G) = (-108, 25)`: `25 · 7865 = 1 mod q`, `108 ≠ 0 mod q`,
`f·G − g·F = 25² + 108² = q`, and each Gram–Schmidt vector is at most as long as its column,
which has `ℓ₂` norm `√q`. -/
theorem tpdOk_witness {α : ℝ} (hα : 1 ≤ α) :
    TpdOk k 12289 α (((25 : ℤ) : Rz (2 ^ k)), ((108 : ℤ) : Rz (2 ^ k))) := by
  have hinv : ∀ a b : ℤ, (a * b : ZMod 12289) = 1 →
      ((a : Rq (2 ^ k) 12289) * (b : Rq (2 ^ k) 12289)) = 1 := fun a b hab => by
    rw [← Int.cast_mul, ← map_intCast (algebraMap (ZMod 12289) (Rq (2 ^ k) 12289)), Int.cast_mul,
      hab, map_one]
  have hu25 : IsUnit (redq (2 ^ k) 12289 ((25 : ℤ) : Rz (2 ^ k))) := by
    rw [map_intCast]
    exact IsUnit.of_mul_eq_one _ (hinv 25 7865 (by decide))
  refine ⟨hu25, ?_, ⟨(-((108 : ℤ) : Rz (2 ^ k)), ((25 : ℤ) : Rz (2 ^ k))), ?_, ?_⟩⟩
  · rw [map_intCast]
    intro h0
    have h1 := hinv 108 5348 (by decide)
    rw [h0, zero_mul] at h1
    -- `R_q` is nontrivial: the coefficient of `1` in `1` is `1 ≠ 0`
    have := congrArg (fun x => (coeffBasis (2 ^ k) (ZMod 12289)).equivFun x 0) h1
    simp only [map_zero, Pi.zero_apply] at this
    rw [show (1 : Rq (2 ^ k) 12289) = coeffBasis (2 ^ k) (ZMod 12289) 0 by
      rw [coeffBasis_apply_pow]; simp, Module.Basis.equivFun_self] at this
    simp at this
  · push_cast; ring
  · refine ciSup_le fun col => ?_
    have h0 := norm_gramSchmidt_le (natCol (castB (truBasis k (witT k)))) col
      (Submodule.zero_mem _)
    rw [sub_zero, norm_natCol_witT] at h0
    refine h0.trans ?_
    have : (0 : ℝ) ≤ √(12289 : ℝ) := Real.sqrt_nonneg _
    push_cast
    nlinarith

/-- `σ_{f,g} = 1.17 · √(q / (2n))`, the width of the Gaussian for `(f, g)` in Falcon. -/
def falconSigmaFG (k : ℕ) : ℝ := 117 / 100 * √(12289 / (2 * 2 ^ k : ℝ))

lemma falconSigmaFG_pos : 0 < falconSigmaFG k := by
  unfold falconSigmaFG; positivity

/-- **`TpdGen(1.17, 12289)`** for `n = 2^k`, with `(f, g)` sampled from `D_{ℤ^{2n}, σ_{f,g}}`. -/
def falconTpdGen : PMF (Trapdoor k × Rq (2 ^ k) 12289) :=
  tpdGen k 12289 (117 / 100) (falconSigmaFG_pos k)

/-- **Lemma 3 for `falconTpdGen`**, as used by the concrete theorems (`TpdGenLemma3`). -/
theorem falconTpdGen_lemma3 : TpdGenLemma3 k (falconTpdGen k) id := fun key hk => by
  obtain ⟨fg, hok, rfl⟩ := tpdGen_key k 12289 (falconSigmaFG_pos k)
    ⟨_, tpdOk_witness k (by norm_num)⟩ key hk
  obtain ⟨h1, h2, h3, -⟩ := tpdOut_lemma3 k 12289 fg hok
  exact ⟨h1, h2, h3⟩

/-- **The public keys of `falconTpdGen` are nonzero**, the remaining part of Lemma 3. -/
theorem falconTpdGen_pk_ne_zero (key : Trapdoor k × Rq (2 ^ k) 12289)
    (hk : falconTpdGen k key ≠ 0) : key.2 ≠ 0 := by
  obtain ⟨fg, hok, rfl⟩ := tpdGen_key k 12289 (falconSigmaFG_pos k)
    ⟨_, tpdOk_witness k (by norm_num)⟩ key hk
  exact (tpdOut_lemma3 k 12289 fg hok).2.2.2

end Falcon12289

/-! ### The concrete theorems for `falconTpdGen`

The theorems of `Instance/Table3.lean` and `Instance/Theorems.lean` for Falcon⁺-512 and
Falcon⁺-1024 with `TpdGen = falconTpdGen k` and `trap = id`, with `hL3` proved by
`falconTpdGen_lemma3`. -/

section Concrete

open Scheme
open scoped ENNReal

/-- CoreFalcon⁺ (`falconP k λ`) with the trapdoor generator `falconTpdGen k`. -/
abbrev falconTpd (k lam : ℕ) [NeZero lam] (M Salt : Type) :=
  falconP k lam (Trapdoor k) M Salt (falconTpdGen k) id

variable {M Salt : Type}

/-- `lemma12_512_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem lemma12_512_tpdGen :
    sInf {Cs : ℕ | binomTerm (falconTpd 9 128 M Salt).pPreSmp.toReal Cs (2 ^ 64) ≤
      (2 : ℝ) ^ (-(128 : ℝ))} ≤ 2 ^ 64 + 2 ^ 50 :=
  lemma12_512_falcon (falconTpdGen 9) id (falconTpdGen_lemma3 9)

/-- `lemma12_1024_falcon` for `falconTpdGen 10`, with `hL3` proved. -/
theorem lemma12_1024_tpdGen :
    sInf {Cs : ℕ | binomTerm (falconTpd 10 256 M Salt).pPreSmp.toReal Cs (2 ^ 64) ≤
      (2 : ℝ) ^ (-(256 : ℝ))} ≤ 2 ^ 64 + 2 ^ 36 :=
  lemma12_1024_falcon (falconTpdGen 10) id (falconTpdGen_lemma3 10)

variable [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt] [Inhabited Salt]

/-- `table3_512_64_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem table3_512_64_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hISIS : (falconTpd 9 128 M Salt).advISIS (QH + 1)
      ((falconTpd 9 128 M Salt).redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconTpd 9 128 M Salt).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) :=
  table3_512_64_falcon (falconTpdGen 9) id A QH ht hSalt hA (falconTpdGen_lemma3 9) hISIS

/-- `table3_512_58_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem table3_512_58_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    (hISIS : (falconTpd 9 128 M Salt).advISIS (QH + 1)
      ((falconTpd 9 128 M Salt).redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconTpd 9 128 M Salt).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(119 : ℝ))) :=
  table3_512_58_falcon (falconTpdGen 9) id A QH ht hSalt hA (falconTpdGen_lemma3 9) hISIS

/-- `table3_1024_64_falcon` for `falconTpdGen 10`, with `hL3` proved. -/
theorem table3_1024_64_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 10) 12289) M Salt
      (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hISIS : (falconTpd 10 256 M Salt).advISIS (QH + 1)
      ((falconTpd 10 256 M Salt).redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    (falconTpd 10 256 M Salt).advUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(25599 / 100 : ℝ))) :=
  table3_1024_64_falcon (falconTpdGen 10) id A QH ht hSalt hA (falconTpdGen_lemma3 10) hISIS

/-- `sec54_suf_512_64_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem sec54_suf_512_64_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hISIS : (falconTpd 9 128 M Salt).advISIS (QH + 1)
      ((falconTpd 9 128 M Salt).redB A (2 ^ 64 + 2 ^ 50) (2 ^ 64 + 2 ^ 50 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : (falconTpd 9 128 M Salt).advSPISIS (2 ^ 64)
      ((falconTpd 9 128 M Salt).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconTpd 9 128 M Salt).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(113 : ℝ))) :=
  sec54_suf_512_64_falcon (falconTpdGen 9) id A QH ht hSalt hA (falconTpdGen_lemma3 9) hISIS
    hSPISIS

/-- `sec54_suf_512_58_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem sec54_suf_512_58_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289)
      (Fin (2 ^ 9) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 58 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 58) QH tr)
    (hISIS : (falconTpd 9 128 M Salt).advISIS (QH + 1)
      ((falconTpd 9 128 M Salt).redB A (2 ^ 58 + 2 ^ 44) (2 ^ 58 + 2 ^ 44 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ))))
    (hSPISIS : (falconTpd 9 128 M Salt).advSPISIS (2 ^ 58)
      ((falconTpd 9 128 M Salt).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(120 : ℝ)))) :
    (falconTpd 9 128 M Salt).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(118 : ℝ))) :=
  sec54_suf_512_58_falcon (falconTpdGen 9) id A QH ht hSalt hA (falconTpdGen_lemma3 9) hISIS
    hSPISIS

/-- `sec54_suf_1024_64_falcon` for `falconTpdGen 10`, with `hL3` proved. -/
theorem sec54_suf_1024_64_tpdGen
    (A : Scheme.Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289)
      (Fin (2 ^ 10) → ℤ))
    (QH : ℕ) {t : ℝ} (ht : 2 ^ 64 + QH ≤ t) (hSalt : Fintype.card Salt = 2 ^ 320)
    (hA : ∀ pk tr, (A pk) tr ≠ 0 → OC.Bounded Qry.isSign (2 ^ 64) QH tr)
    (hISIS : (falconTpd 10 256 M Salt).advISIS (QH + 1)
      ((falconTpd 10 256 M Salt).redB A (2 ^ 64 + 2 ^ 36) (2 ^ 64 + 2 ^ 36 + 1)) ≤
        ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ))))
    (hSPISIS : (falconTpd 10 256 M Salt).advSPISIS (2 ^ 64)
      ((falconTpd 10 256 M Salt).redC A) ≤ ENNReal.ofReal (t * (2 : ℝ) ^ (-(278 : ℝ)))) :
    (falconTpd 10 256 M Salt).advSUFlim A / ENNReal.ofReal t ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(254 : ℝ))) :=
  sec54_suf_1024_64_falcon (falconTpdGen 10) id A QH ht hSalt hA (falconTpdGen_lemma3 10) hISIS
    hSPISIS

/-- `theorem1_falcon512` for `falconTpdGen 9`, with `hL3` proved. -/
theorem theorem1_falcon512_tpdGen
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ)) (Cs Qs QH : ℕ)
    {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 9 128 M Salt).advUFlim A ≤
        ((falconTpd 9 128 M Salt).rU au ^ Cs * (rPcoset 9 128 (falconTpdGen 9) id ap ^ Cs *
          (falconTpd 9 128 M Salt).advISIS (QH + 1)
            ((falconTpd 9 128 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconTpd 9 128 M Salt).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  theorem1_falcon512 (falconTpdGen 9) id (falconTpdGen_lemma3 9) A Cs Qs QH hau hap hA

/-- `theorem1_falcon1024` for `falconTpdGen 10`, with `hL3` proved. -/
theorem theorem1_falcon1024_tpdGen
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 10 256 M Salt).advUFlim A ≤
        ((falconTpd 10 256 M Salt).rU au ^ Cs * (rPcoset 10 256 (falconTpdGen 10) id ap ^ Cs *
          (falconTpd 10 256 M Salt).advISIS (QH + 1)
            ((falconTpd 10 256 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconTpd 10 256 M Salt).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  theorem1_falcon1024 (falconTpdGen 10) id (falconTpdGen_lemma3 10) A Cs Qs QH hau hap hA

/-- `remark1_falcon512` for `falconTpdGen 9`, with `hL3` proved. -/
theorem remark1_falcon512_tpdGen
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ)) (Cs Qs QH : ℕ)
    {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 9 128 M Salt).advUFstarLim A ≤
        ((falconTpd 9 128 M Salt).rU au ^ Cs * (rPcoset 9 128 (falconTpdGen 9) id ap ^ Cs *
          (falconTpd 9 128 M Salt).advISIS (QH + 1)
            ((falconTpd 9 128 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconTpd 9 128 M Salt).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  remark1_falcon512 (falconTpdGen 9) id (falconTpdGen_lemma3 9) A Cs Qs QH hau hap hA

/-- `remark1_falcon1024` for `falconTpdGen 10`, with `hL3` proved. -/
theorem remark1_falcon1024_tpdGen
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 10 256 M Salt).advUFstarLim A ≤
        ((falconTpd 10 256 M Salt).rU au ^ Cs * (rPcoset 10 256 (falconTpdGen 10) id ap ^ Cs *
          (falconTpd 10 256 M Salt).advISIS (QH + 1)
            ((falconTpd 10 256 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
          + binomCdf (falconTpd 10 256 M Salt).pPreSmp Cs (Qs + 1)
          + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  remark1_falcon1024 (falconTpdGen 10) id (falconTpdGen_lemma3 10) A Cs Qs QH hau hap hA

/-- `theorem2_falcon512` for `falconTpdGen 9`, with `hL3` proved. -/
theorem theorem2_falcon512_tpdGen
    (A : Adversary (Rq (2 ^ 9) 12289) M Salt (Rq (2 ^ 9) 12289) (Fin (2 ^ 9) → ℤ)) (Cs Qs QH : ℕ)
    {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 9 128 M Salt).advSUFlim A ≤
      ((falconTpd 9 128 M Salt).rU au ^ Cs * (rPcoset 9 128 (falconTpdGen 9) id ap ^ Cs *
          (falconTpd 9 128 M Salt).advISIS (QH + 1)
            ((falconTpd 9 128 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
        + binomCdf (falconTpd 9 128 M Salt).pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (rPcoset 9 128 (falconTpdGen 9) id ap ^ Cs *
            ((falconTpd 9 128 M Salt).advSPISIS Qs
              ((falconTpd 9 128 M Salt).redC A) +
              binomCdf (falconTpd 9 128 M Salt).pPreSmp Cs (Qs + 1))) ^ ((ap - 1) / ap)
        + binomCdf (falconTpd 9 128 M Salt).pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) (falconTpd 9 128 M Salt).pPreSmp Qs QH :=
  theorem2_falcon512 (falconTpdGen 9) id (falconTpdGen_lemma3 9) A Cs Qs QH hau hap hA

/-- `theorem2_falcon1024` for `falconTpdGen 10`, with `hL3` proved. -/
theorem theorem2_falcon1024_tpdGen
    (A : Adversary (Rq (2 ^ 10) 12289) M Salt (Rq (2 ^ 10) 12289) (Fin (2 ^ 10) → ℤ))
    (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au) (hap : 1 < ap)
    (hA : ∀ pk t, (A pk) t ≠ 0 → OC.Bounded Qry.isSign Qs QH t) :
    (falconTpd 10 256 M Salt).advSUFlim A ≤
      ((falconTpd 10 256 M Salt).rU au ^ Cs * (rPcoset 10 256 (falconTpdGen 10) id ap ^ Cs *
          (falconTpd 10 256 M Salt).advISIS (QH + 1)
            ((falconTpd 10 256 M Salt).redB A Cs (Cs + 1))) ^ ((ap - 1) / ap))
            ^ ((au - 1) / au)
        + binomCdf (falconTpd 10 256 M Salt).pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
        + (rPcoset 10 256 (falconTpdGen 10) id ap ^ Cs *
            ((falconTpd 10 256 M Salt).advSPISIS Qs
              ((falconTpd 10 256 M Salt).redC A) +
              binomCdf (falconTpd 10 256 M Salt).pPreSmp Cs (Qs + 1))) ^ ((ap - 1) / ap)
        + binomCdf (falconTpd 10 256 M Salt).pPreSmp Cs (Qs + 1)
        + claim7Term (Salt := Salt) (falconTpd 10 256 M Salt).pPreSmp Qs QH :=
  theorem2_falcon1024 (falconTpdGen 10) id (falconTpdGen_lemma3 10) A Cs Qs QH hau hap hA

/-- `cor3_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem cor3_tpdGen :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2)) + 120 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) 120 (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2))) ∧
      (72955 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 50) 120 (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) 120
            (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ≤ 72965 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(120 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (rPcoset 9 128 (falconTpdGen 9) id a).toReal ^ (2 ^ 64 + 2 ^ 50) *
          x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ :=
  cor3_falcon (falconTpdGen 9) id (falconTpdGen_lemma3 9)

/-- `cor4_falcon` for `falconTpdGen 9`, with `hL3` proved. -/
theorem cor4_tpdGen :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 50 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2)) + (233 / 2) / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2) (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2))) ∧
      (7188 / 100 ≤ eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2)
          (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 50) (233 / 2)
            (falconEps 128 ^ 2 / (1 - falconEps 128) ^ 2) ≤ 7189 / 100) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(233 / 2 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ ((falconTpd 9 128 M Salt).rU a).toReal ^
          (2 ^ 64 + 2 ^ 50) * x ^ ((a - 1) / a)) →
          -logb 2 x - 35 / 10 ≤ -logb 2 p₂ :=
  cor4_falcon (falconTpdGen 9) id (falconTpdGen_lemma3 9)

/-- `cor5_falcon` for `falconTpdGen 10`, with `hL3` proved. -/
theorem cor5_tpdGen :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2)) + 278 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 278 (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2))) ∧
      (157045 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 278
          (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 278
            (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ≤ 157055 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(278 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ (rPcoset 10 256 (falconTpdGen 10) id a).toReal ^ (2 ^ 64 + 2 ^ 36) *
          x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ :=
  cor5_falcon (falconTpdGen 10) id (falconTpdGen_lemma3 10)

/-- `cor6_falcon` for `falconTpdGen 10`, with `hL3` proved. -/
theorem cor6_tpdGen :
    (∀ a : ℝ, 1 < a → (HasDerivAt (fun a => (2 ^ 64 + 2 ^ 36 : ℝ) *
        logb 2 (1 + 2 * a * (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2)) + 274 / a) 0 a ↔
          a = eq5Order (2 ^ 64 + 2 ^ 36) 274 (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2))) ∧
      (155915 / 1000 ≤ eq5Order (2 ^ 64 + 2 ^ 36) 274
          (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ∧
        eq5Order (2 ^ 64 + 2 ^ 36) 274
            (falconEps 256 ^ 2 / (1 - falconEps 256) ^ 2) ≤ 155925 / 1000) ∧
      ∀ x : ℝ, (2 : ℝ) ^ (-(274 : ℝ)) ≤ x → ∀ p₂ : ℝ, 0 < p₂ →
        (∀ a : ℝ, 1 < a → p₂ ≤ ((falconTpd 10 256 M Salt).rU a).toReal ^
          (2 ^ 64 + 2 ^ 36) * x ^ ((a - 1) / a)) →
          -logb 2 x - 4 ≤ -logb 2 p₂ :=
  cor6_falcon (falconTpdGen 10) id (falconTpdGen_lemma3 10)

end Concrete

end Falcon
