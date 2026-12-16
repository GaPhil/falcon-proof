import FalconProof.Cited.PoissonZ

/-!
# The smoothing parameter of `ℤ^ι`

The paper defines the (scaled) smoothing parameter `η_ε(Λ)` as the smallest `s > 0` with
`ρ_{1/(2πs)}(Λ* ∖ {0}) ≤ ε` (preliminaries, before Lemma 4). For `Λ = ℤ^ι` the dual lattice is
`ℤ^ι` itself, so

* `dualMass ι s = ρ_{1/(2πs)}(ℤ^ι ∖ {0}) = ∑_{k ∈ ℤ^ι, k ≠ 0} exp(-2π²s²‖k‖₂²)`;
* `smoothingZn ι ε = η_ε(ℤ^ι) = inf {s > 0 : dualMass ι s ≤ ε}`.

Main facts:
* `dualMass_eq`: `dualMass ι s = θ(s)^n - 1`, with `θ(s) = ρ_{1/(2πs)}(ℤ)` and `n = |ι|`;
* `thetaZ_le`: `θ(s) ≤ (1+q)/(1-q)` for `q = exp(-2π²s²)`;
* `dualMass_at_bound_le`: `dualMass ι s₀ ≤ ε` at `s₀ = (1/π) √(ln(2n(1+1/ε))/2)` (the computation
  behind Lemma 4);
* `smoothingZn_le_iff`: for `ε > 0` and `s > 0`, `η_ε(ℤ^ι) ≤ s ↔ dualMass ι s ≤ ε`; in particular
  the infimum is attained.
-/

open Real Finset

noncomputable section

namespace Falcon

variable (ι : Type*) [Fintype ι]

/-- `ρ_{1/(2πs)}(ℤ^ι ∖ {0})`, the Gaussian mass of the nonzero points of `(ℤ^ι)* = ℤ^ι`. -/
def dualMass (s : ℝ) : ℝ := ∑' k : ι → ℤ, if k = 0 then 0 else rho (1 / (2 * π * s)) k

/-- The smoothing parameter `η_ε(ℤ^ι)` in the paper's units: the infimum of all `s > 0` with
`ρ_{1/(2πs)}(ℤ^ι ∖ {0}) ≤ ε`. By `smoothingZn_le_iff` the infimum is attained for `ε > 0`. -/
def smoothingZn (ε : ℝ) : ℝ := sInf {s : ℝ | 0 < s ∧ dualMass ι s ≤ ε}

/-- `θ(s) = ρ_{1/(2πs)}(ℤ) = ∑_{k ∈ ℤ} exp(-2π²s²k²)`. -/
def thetaZ (s : ℝ) : ℝ := ∑' k : ℤ, rho1 (1 / (2 * π * s)) k

variable {ι}

lemma rho_zero (s : ℝ) : rho s (0 : ι → ℤ) = 1 := by simp [rho]

/-- `ρ_{1/(2πs)}(k) = exp(-2π²s²‖k‖₂²)` on `ℤ^ι`. -/
lemma rho_dual (s : ℝ) (k : ι → ℤ) :
    rho (1 / (2 * π * s)) k = exp (-(2 * π ^ 2 * s ^ 2) * ∑ i, ((k i : ℝ)) ^ 2) := by
  unfold rho
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · congr 1
    have := pi_pos.ne'
    field_simp

/-- `ρ_s(ℤ^ι) = ρ_s(ℤ)^n`. -/
lemma tsum_rho_eq_pow {s : ℝ} (hs : 0 < s) :
    ∑' x : ι → ℤ, rho s x = (∑' k : ℤ, rho1 s k) ^ Fintype.card ι := by
  have h := hasSum_pi_prod (fun _ : ι => rho1 s) (fun _ j => (rho1_pos s j).le)
    (fun _ => summable_rho1 hs)
  rw [prod_const, card_univ] at h
  rw [← h.tsum_eq]
  exact tsum_congr fun x => rho_eq_prod s x

lemma summable_dualMass {s : ℝ} (hs : 0 < s) :
    Summable fun k : ι → ℤ => if k = 0 then 0 else rho (1 / (2 * π * s)) k :=
  (summable_rho (ι := ι) (s := 1 / (2 * π * s)) (by positivity)).of_nonneg_of_le
    (fun k => by split_ifs <;> simp [(rho_pos _ k).le])
    (fun k => by split_ifs <;> simp [(rho_pos _ k).le])

/-- `ρ_{1/(2πs)}(ℤ^ι ∖ {0}) = θ(s)^n - 1`. -/
lemma dualMass_eq {s : ℝ} (hs : 0 < s) : dualMass ι s = thetaZ s ^ Fintype.card ι - 1 := by
  have h := (summable_rho (ι := ι) (s := 1 / (2 * π * s)) (by positivity)).tsum_eq_add_tsum_ite 0
  rw [tsum_rho_eq_pow (by positivity), rho_zero] at h
  rw [thetaZ, h, dualMass]
  ring

lemma dualMass_nonneg (s : ℝ) : 0 ≤ dualMass ι s :=
  tsum_nonneg fun k => by split_ifs <;> simp [(rho_pos _ k).le]

lemma thetaZ_eq_one_add {s : ℝ} (hs : 0 < s) : thetaZ s = 1 + dualMass (Fin 1) s := by
  rw [dualMass_eq hs, Fintype.card_fin, pow_one]; ring

lemma one_le_thetaZ {s : ℝ} (hs : 0 < s) : 1 ≤ thetaZ s := by
  rw [thetaZ_eq_one_add hs]; linarith [dualMass_nonneg (ι := Fin 1) s]

lemma thetaZ_pos {s : ℝ} (hs : 0 < s) : 0 < thetaZ s := lt_of_lt_of_le one_pos (one_le_thetaZ hs)

/-- `θ` is antitone on `(0, ∞)`. -/
lemma thetaZ_anti {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') : thetaZ s' ≤ thetaZ s := by
  refine (summable_rho1_dual (hs.trans_le hss')).tsum_le_tsum (fun k => ?_)
    (summable_rho1_dual hs)
  rw [rho1_dual, rho1_dual]
  refine exp_le_exp.2 ?_
  have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le hss' 2
  have hk := sq_nonneg (k : ℝ)
  have hp : 0 ≤ 2 * π ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hp) hk
  linarith

/-- `ρ_{1/(2πs)}(ℤ^ι ∖ {0})` is antitone in `s > 0`. -/
lemma dualMass_anti {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') : dualMass ι s' ≤ dualMass ι s := by
  rw [dualMass_eq hs, dualMass_eq (hs.trans_le hss')]
  have := pow_le_pow_left₀ (thetaZ_pos (hs.trans_le hss')).le (thetaZ_anti hs hss')
    (Fintype.card ι)
  linarith

/-- `θ(s) ≤ (1+q)/(1-q)` with `q = exp(-2π²s²)`, since `exp(-2π²s²k²) ≤ q^|k|`. -/
lemma thetaZ_le {s : ℝ} (hs : 0 < s) :
    thetaZ s ≤ (1 + exp (-(2 * π ^ 2 * s ^ 2))) / (1 - exp (-(2 * π ^ 2 * s ^ 2))) := by
  set q := exp (-(2 * π ^ 2 * s ^ 2)) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]; have := pi_pos; have := sq_pos_of_pos hs
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  have hS := summable_rho1_dual hs
  set f := rho1 (1 / (2 * π * s))
  have hf : ∀ n : ℕ, f (n + 1) = q ^ ((n + 1) ^ 2) := by
    intro n
    simp only [f, rho1_dual, hq]
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hfneg : ∀ n : ℕ, f (-(n + 1)) = f (n + 1) := by
    intro n; simp only [f, rho1_dual]; congr 2; push_cast; ring
  have hinj : Function.Injective fun n : ℕ => ((n : ℤ) + 1) := fun a b h => by simpa using h
  have hinj' : Function.Injective fun n : ℕ => -((n : ℤ) + 1) := fun a b h => by simpa using h
  have h1 : Summable fun n : ℕ => f (n + 1) := hS.comp_injective hinj
  have h2 : Summable fun n : ℕ => f (-(n + 1)) := hS.comp_injective hinj'
  have hsplit := tsum_of_add_one_of_neg_add_one h1 h2
  have hgeo : HasSum (fun n : ℕ => q ^ (n + 1)) (q / (1 - q)) := by
    have := (hasSum_geometric_of_lt_one hq0.le hq1).mul_left q
    simpa [pow_succ, mul_comm, div_eq_mul_inv] using this
  have hle : ∑' n : ℕ, f (n + 1) ≤ q / (1 - q) := by
    refine h1.tsum_le_tsum (fun n => ?_) hgeo.summable |>.trans_eq hgeo.tsum_eq
    rw [hf]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  rw [thetaZ, hsplit, tsum_congr hfneg, show f 0 = 1 from rho1_zero _]
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ ∑' n : ℕ, f (n + 1) := tsum_nonneg fun n => (rho1_pos _ _).le
  rw [le_div_iff₀ (by linarith)] at hle
  nlinarith

/-- `2ε/(2+ε) ≤ ln(1+ε)` for `ε ≥ 0`: the first term of the series
`ln((1+x)/(1-x)) = 2 ∑ x^(2k+1)/(2k+1)` at `x = ε/(2+ε)`. -/
lemma two_mul_div_le_log_one_add {ε : ℝ} (hε : 0 ≤ ε) : 2 * ε / (2 + ε) ≤ log (1 + ε) := by
  set x := ε / (2 + ε)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  have h0 := le_hasSum h 0 (fun k _ => by positivity)
  have e : log (1 + x) - log (1 - x) = log (1 + ε) := by
    rw [← log_div (by linarith) (by linarith)]
    congr 1
    simp only [x]
    field_simp
    ring
  rw [e] at h0
  simpa [x, mul_div_assoc] using h0

/-- `((1+q)/(1-q))^N ≤ 1 + ε` for `q = ε/(2N(1+ε))`, `N ≥ 1`, `ε > 0`. -/
lemma ratio_pow_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ((1 + ε / (2 * N * (1 + ε))) / (1 - ε / (2 * N * (1 + ε)))) ^ N ≤ 1 + ε := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set q := ε / (2 * N * (1 + ε)) with hq
  have hq0 : 0 < q := by positivity
  have hqle : q ≤ ε / (2 * (1 + ε)) := by
    rw [hq]
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)
  have hq1 : q < 1 := by
    refine hqle.trans_lt ?_
    rw [div_lt_one (by positivity)]; linarith
  have h1q : 0 < 1 - q := by linarith
  have e1 : (1 + q) / (1 - q) = 2 * q / (1 - q) + 1 := by field_simp; ring
  have hexp : ((1 + q) / (1 - q)) ^ N ≤ exp (N * (2 * q / (1 - q))) := by
    rw [exp_nat_mul, e1]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) N
  refine hexp.trans ?_
  rw [← exp_log (by linarith : (0 : ℝ) < 1 + ε), exp_le_exp]
  refine le_trans ?_ (two_mul_div_le_log_one_add hε.le)
  -- `N·2q/(1-q) = ε/((1+ε)(1-q)) ≤ 2ε/(2+ε)` iff `2(1+ε)q ≤ ε`
  have hNq : (N : ℝ) * q = ε / (2 * (1 + ε)) := by
    rw [hq]; field_simp
  have hq2 : 2 * (1 + ε) * q ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hqle; linarith
  rw [mul_div_assoc', div_le_div_iff₀ h1q (by linarith)]
  have : (N : ℝ) * (2 * q) = ε / (1 + ε) := by
    rw [← mul_assoc, mul_comm (N : ℝ) 2, mul_assoc, hNq]; field_simp
  rw [this, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- The bound of Lemma 4 for `ℤ^ι` with `n = |ι| ≥ 1`:
`s₀ = (1/π) √(ln(2n(1+1/ε))/2)` satisfies `ρ_{1/(2πs₀)}(ℤ^ι ∖ {0}) ≤ ε`. -/
theorem dualMass_at_bound_le (hι : 1 ≤ Fintype.card ι) {ε : ℝ} (hε : 0 < ε) :
    0 < 1 / π * √(log (2 * Fintype.card ι * (1 + 1 / ε)) / 2) ∧
      dualMass ι (1 / π * √(log (2 * Fintype.card ι * (1 + 1 / ε)) / 2)) ≤ ε := by
  set N := Fintype.card ι
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hι
  set M : ℝ := 2 * N * (1 + 1 / ε) with hM
  have hM1 : 1 < M := by
    have : 1 < 1 + 1 / ε := by have := one_div_pos.2 hε; linarith
    rw [hM]; nlinarith
  have hL : 0 < log M := log_pos hM1
  set s₀ := 1 / π * √(log M / 2)
  have hpi := pi_pos
  have hs₀ : 0 < s₀ := by positivity
  refine ⟨hs₀, ?_⟩
  -- `exp(-2π²s₀²) = 1/M = ε/(2N(1+ε))`
  have hsq : 2 * π ^ 2 * s₀ ^ 2 = log M := by
    simp only [s₀]
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
  have hq : exp (-(2 * π ^ 2 * s₀ ^ 2)) = ε / (2 * N * (1 + ε)) := by
    rw [hsq, exp_neg, exp_log (by linarith), hM]
    field_simp
    ring
  rw [dualMass_eq hs₀]
  have hθ := thetaZ_le hs₀
  rw [hq] at hθ
  have := pow_le_pow_left₀ (thetaZ_pos hs₀).le hθ N
  linarith [ratio_pow_le hι hε]

lemma smoothingSet_nonempty {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ | 0 < s ∧ dualMass ι s ≤ ε}.Nonempty := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h1
  · refine ⟨1, one_pos, ?_⟩
    rw [dualMass_eq one_pos, h0, pow_zero, sub_self]; exact hε.le
  · exact ⟨_, dualMass_at_bound_le h1 hε⟩

lemma smoothingZn_nonneg (ε : ℝ) : 0 ≤ smoothingZn ι ε :=
  Real.sInf_nonneg fun _ hs => hs.1.le

/-- For `ε > 0` and `s > 0`: `η_ε(ℤ^ι) ≤ s` iff `ρ_{1/(2πs)}(ℤ^ι ∖ {0}) ≤ ε`. -/
theorem smoothingZn_le_iff {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    smoothingZn ι ε ≤ s ↔ dualMass ι s ≤ ε := by
  set S := {s : ℝ | 0 < s ∧ dualMass ι s ≤ ε}
  have hne : S.Nonempty := smoothingSet_nonempty hε
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1.le⟩
  constructor
  · intro h
    rcases h.lt_or_eq with hlt | heq
    · obtain ⟨s', ⟨hs', hd⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
      exact (dualMass_anti hs' hlt'.le).trans hd
    · -- the infimum is attained: every finite partial sum is continuous in `s`
      have hmem : s ∈ closure S := heq ▸ csInf_mem_closure hne hbdd
      refine (summable_dualMass hs).tsum_le_of_sum_le fun F => ?_
      have hcl : IsClosed {t : ℝ | ∑ k ∈ F, (if k = 0 then 0 else
          exp (-(2 * π ^ 2 * t ^ 2) * ∑ i, ((k i : ℝ)) ^ 2)) ≤ ε} :=
        isClosed_le (continuous_finsetSum _ fun k _ => by
          split_ifs <;> fun_prop) continuous_const
      have hsub : S ⊆ {t : ℝ | ∑ k ∈ F, (if k = 0 then 0 else
          exp (-(2 * π ^ 2 * t ^ 2) * ∑ i, ((k i : ℝ)) ^ 2)) ≤ ε} := by
        intro t ⟨ht, hd⟩
        refine le_trans (le_of_eq ?_) (((summable_dualMass ht).sum_le_tsum F
          fun k _ => by split_ifs <;> simp [(rho_pos _ k).le]).trans hd)
        refine sum_congr rfl fun k _ => ?_
        split_ifs
        · rfl
        · rw [rho_dual]
      have := hcl.closure_subset_iff.2 hsub hmem
      refine le_trans (le_of_eq ?_) this
      refine sum_congr rfl fun k _ => ?_
      split_ifs
      · rfl
      · rw [rho_dual]
  · intro h
    exact csInf_le hbdd ⟨hs, h⟩

end Falcon
