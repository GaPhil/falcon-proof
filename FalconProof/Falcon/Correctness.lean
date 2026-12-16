import FalconProof.Falcon.Uncapped

/-!
# Definition 1 (correctness error) and the correctness of CoreFalcon⁺ (Figure 6)

* `SigScheme`, `SigScheme.def1_corrErr`: a signature scheme `(Gen, Sgn, Ver)` and its
  `ε`-correctness error (Definition 1), stated in the random oracle model of this
  formalisation: `Sgn` and `Ver` may query the random oracle, whose lazily sampled table is the
  state `σ`. The probability is over the coins of `Sgn` and the random oracle's fresh answers,
  for every key pair in the support of `Gen`, every message and every table.
* `Scheme.coreFalconPlus L`: CoreFalcon⁺ `= (Gen, Sgn⁺, Ver)` of Figure 6, with the signing
  loop of the games (`signImpl`, capped at `L` repetitions, after which a default signature is
  returned) and the verification `c := H(pk, r, m)`, `‖(c − s₂·h mod q, s₂)‖₂ ≤ β` of the
  winning condition `Win`.
* `corefalcon_correct`: CoreFalcon⁺ with cap `L` has correctness error `(1 − p_PreSmp,β)^L`.

The paper states no correctness result for CoreFalcon⁺. Its `Sgn⁺` repeats until the preimage
is short, so every signature it outputs verifies. The theorem says the same for the capped loop:
a signature returned by a successful repetition verifies with probability `1`, and the loop
returns the default signature only if all `L` repetitions fail, which has probability at most
`(1 − p_PreSmp,β)^L`.

The abstract `Scheme` does not say that `PreSmp(B, s, (c, 0))` returns a preimage of `c`, nor
that recomputing `s₁ := c − s₂·h mod q` from `(c, s₂)` gives a vector at most as long as the
sampled one. The theorem takes the combination of both as the hypothesis `hver`: for every key
pair in the support of `Gen`, every `c` and every short `s` in the support of
`PreSmp(B, s, (c, 0))`, `comp(pk, c, proj s)` is short.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-- **A signature scheme (Definition 1)** in the random oracle model: key generation, and
signing and verification algorithms that may query the random oracle, whose state is `σ`. -/
structure SigScheme (SK PK M Sig σ : Type) where
  /-- `(sk, pk) ← Gen`. -/
  gen : PMF (SK × PK)
  /-- `σ ← Sgn(sk, m)`, with the random oracle state before and after. -/
  sgn : SK × PK → M → σ → PMF (Sig × σ)
  /-- `b ← Ver(pk, m, σ)`, with the random oracle state before and after. -/
  ver : PK → M → Sig → σ → PMF (Bool × σ)

namespace SigScheme

variable {SK PK M Sig σ : Type}

/-- **`ε`-correctness error (Definition 1).** For all `(sk, pk) ∈ sup(Gen)`, every message `m`
and every random oracle state, `Pr[Ver(pk, m, Sgn(sk, m)) ≠ 1] ≤ ε`, the probability taken over
the coins of `Sgn` and the random oracle. -/
def def1_corrErr (Sg : SigScheme SK PK M Sig σ) (ε : ℝ≥0∞) : Prop :=
  ∀ k ∈ Sg.gen.support, ∀ (m : M) (st : σ),
    ((Sg.sgn k m st).bind fun y => Sg.ver k.2 m y.1 y.2).toOuterMeasure {b | b.1 ≠ true} ≤ ε

end SigScheme

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St

omit [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited C] in
/-- **The capped repeat loop of `Sgn⁺`.** If every repetition fails with probability at most
`q` and every successful repetition gives an outcome on which `g` vanishes, the expectation of
a function `g ≤ 1` of the loop's outcome is at most `q^L`. -/
theorem signLoop_true_tsum_le (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) (g : (Salt × T) × St PK M Salt C T → ℝ≥0∞) (hg : ∀ y, g y ≤ 1) {q : ℝ≥0∞}
    (hq : ∀ st, (tr st).toOuterMeasure {y | y.1 = none} ≤ q)
    (hgood : ∀ st, ∀ y ∈ (tr st).support, ∀ σ, y.1 = some σ → g (σ, y.2.addSig m σ) = 0) :
    ∀ (L : ℕ) (st : St PK M Salt C T),
      ∑' x, Scheme.signLoop true tr m L st x * g x ≤ q ^ L := by
  intro L
  induction L with
  | zero => intro st; rw [Scheme.signLoop, tsum_pure_mul, pow_zero]; exact hg _
  | succ L ih =>
    intro st
    rw [Scheme.signLoop, tsum_bind_mul]
    calc ∑' y, tr st y * ∑' x, (if true = false ∧ y.2.ok = false then PMF.pure (default, y.2)
            else match y.1 with
              | some σ => PMF.pure (σ, y.2.addSig m σ)
              | none => Scheme.signLoop true tr m L y.2) x * g x
        ≤ ∑' y, {y : Option (Salt × T) × St PK M Salt C T | y.1 = none}.indicator (tr st) y *
            q ^ L := ENNReal.tsum_le_tsum fun y => by
          by_cases hy : tr st y = 0
          · simp [hy]
          rcases y with ⟨_ | σ, st'⟩
          · simp only [Bool.true_eq_false, false_and, ↓reduceIte, Set.mem_ofPred_eq,
              Set.indicator_of_mem]
            exact mul_le_mul_right (ih st') _
          · simp only [Bool.true_eq_false, false_and, ↓reduceIte, tsum_pure_mul]
            rw [hgood st _ ((PMF.mem_support_iff _ _).2 hy) σ rfl]
            simp
      _ = (tr st).toOuterMeasure {y | y.1 = none} * q ^ L := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right]
      _ ≤ q * q ^ L := mul_le_mul_left (hq st) _
      _ = q ^ (L + 1) := (pow_succ' q L).symm

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- **CoreFalcon⁺ `= (Gen, Sgn⁺, Ver)` (Figure 6).** `Sgn⁺` is the signing loop of the games,
capped at `L` repetitions; `Ver` computes `c := H(pk, r, m)` and checks
`‖(c − s₂·h mod q, s₂)‖₂ ≤ β`, the condition of `Win`. -/
def coreFalconPlus (L : ℕ) : SigScheme SK PK M (Salt × T) (St PK M Salt C T) where
  gen := S.gen
  sgn := fun k m st => S.signImpl true 0 L (S.preSmp k.1) k.2 (S.csReal k.1 k.2) st m
  ver := fun pk m σ st =>
    (hashLazy st (pk, σ.1, m)).map fun z => (S.short (S.comp pk z.1 σ.2), z.2)

/-- **Correctness of CoreFalcon⁺ (Definition 1, Figure 6).** If for every key pair in the
support of `Gen` every short `s ← PreSmp(B, s, (c, 0))` gives a short recomputed vector
`(c − s₂·h mod q, s₂)` (`hver`), then CoreFalcon⁺ with the signing loop capped at `L` has
correctness error `(1 − p_PreSmp,β)^L`. A signature output by a successful repetition verifies
with probability `1`; the error is the probability that all `L` repetitions fail. -/
theorem corefalcon_correct
    (hver : ∀ k ∈ S.gen.support, ∀ c, ∀ s ∈ (S.preSmp k.1 c).support, S.short s = true →
      S.short (S.comp k.2 c (S.proj s)) = true) (L : ℕ) :
    (S.coreFalconPlus L).def1_corrErr ((1 - S.pPreSmp) ^ L) := by
  intro k hk m st
  have hp := S.pPreSmp_le k ((PMF.mem_support_iff _ _).1 hk)
  rw [PMF.toOuterMeasure_bind_apply]
  change ∑' y, S.signImpl true 0 L (S.preSmp k.1) k.2 (S.csReal k.1 k.2) st m y *
      ((S.coreFalconPlus L).ver k.2 m y.1 y.2).toOuterMeasure {b | b.1 ≠ true} ≤ _
  simp only [signImpl, Bool.true_eq_false, false_and, ↓reduceIte]
  refine signLoop_true_tsum_le _ m _ (fun y => toOuterMeasure_le_one _ _) (fun st' => ?_)
    (fun st' y hy σ hσ => ?_) L st
  · simp only [trial, ↓reduceIte]
    exact S.trialCore_true_none_le _ k.2 _ m st' hp (S.csReal_short_ge k.1 k.2 hp)
  -- a successful repetition programmed or found `H(pk, r, m) = c` with a short preimage of `c`
  obtain ⟨c, s, hs, hshort, hσ', hlook⟩ : ∃ c, ∃ s ∈ (S.preSmp k.1 c).support,
      S.short s = true ∧ σ = (σ.1, S.proj s) ∧ List.lookup (k.2, σ.1, m) y.2.tab = some c := by
    simp only [trial, ↓reduceIte, trialCore, PMF.mem_support_bind_iff] at hy
    obtain ⟨r, -, hr⟩ := hy
    split at hr
    · rename_i c hc
      simp only [PMF.support_map, Set.mem_image] at hr
      obtain ⟨s, hs, rfl⟩ := hr
      by_cases hsh : S.short s = true
      · simp only [hsh, ↓reduceIte, Option.some.injEq] at hσ
        subst hσ
        exact ⟨c, s, hs, hsh, rfl, hc⟩
      · simp [hsh] at hσ
    · rw [PMF.support_map, Set.mem_image] at hr
      obtain ⟨⟨c, s⟩, hcs, rfl⟩ := hr
      simp only [csReal, pjoint, PMF.mem_support_bind_iff, PMF.support_map,
        Set.mem_image, Prod.mk.injEq] at hcs
      obtain ⟨c', -, s', hs', rfl, rfl⟩ := hcs
      by_cases hsh : S.short s' = true
      · simp only [trialOut, hsh, ↓reduceIte, Option.some.injEq] at hσ
        subst hσ
        exact ⟨c', s', hs', hsh, rfl, by simp [trialOut]⟩
      · simp [trialOut, hsh] at hσ
  have hlook' : List.lookup (k.2, σ.1, m) (y.2.addSig m σ).tab = some c := hlook
  change ((hashLazy (y.2.addSig m σ) (k.2, σ.1, m)).map fun z =>
      (S.short (S.comp k.2 z.1 σ.2), z.2)).toOuterMeasure {b | b.1 ≠ true} = 0
  rw [hashLazy_of_some hlook', PMF.pure_map, PMF.toOuterMeasure_pure_apply, hσ']
  simp [hver k hk c s hs hshort]

end Scheme

end Falcon
