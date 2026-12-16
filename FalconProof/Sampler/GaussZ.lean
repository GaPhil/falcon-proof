import FalconProof.Lattice.Gaussian

/-!
# The one-dimensional discrete Gaussian `D_{ℤ, s, c}`

`rhoC s c x = exp(-(x - c)²/(2s²))` for `x : ℤ`, its total mass `rhoZ s c = ρ_{s,c}(ℤ)`, and the
distribution `gaussZ s c` with `gaussZ s c x = ρ_{s,c}(x) / ρ_{s,c}(ℤ)` for `s > 0`.
[MR04, Lemma 4.4] for `ℤ` is `mr04_lemma44` in `Cited/MR04.lean`.
-/

open Real

noncomputable section

namespace Falcon

/-- `ρ_{s,c}(x) = exp(-(x - c)²/(2s²))`. -/
def rhoC (s c : ℝ) (x : ℤ) : ℝ := exp (-((x : ℝ) - c) ^ 2 / (2 * s ^ 2))

lemma rhoC_pos (s c : ℝ) (x : ℤ) : 0 < rhoC s c x := exp_pos _

/-- `ρ_{s,c}` is summable over `ℤ` (via the Jacobi theta series). -/
theorem summable_rhoC {s : ℝ} (hs : 0 < s) (c : ℝ) : Summable (rhoC s c) := by
  set τ : ℝ := 1 / (2 * π * s ^ 2)
  set w : ℝ := -c / (2 * π * s ^ 2)
  have hτ : 0 < (Complex.I * τ).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    positivity
  have h := ((summable_jacobiTheta₂_term_iff (Complex.I * w) (Complex.I * τ)).2 hτ).norm
  refine (h.mul_left (exp (-c ^ 2 / (2 * s ^ 2)))).congr fun n => ?_
  rw [norm_jacobiTheta₂_term, rhoC, ← exp_add]
  congr 1
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, τ, w]
  field_simp
  ring

/-- `ρ_{s,c}(ℤ)`. -/
def rhoZ (s c : ℝ) : ℝ := ∑' x : ℤ, rhoC s c x

lemma rhoZ_pos {s : ℝ} (hs : 0 < s) (c : ℝ) : 0 < rhoZ s c :=
  (summable_rhoC hs c).tsum_pos (fun x => (rhoC_pos s c x).le) 0 (rhoC_pos s c 0)

/-- The discrete Gaussian `D_{ℤ, s, c}`. It is used only for `s > 0`; for `s ≤ 0` it is the point
mass at `0`, so that the samplers are defined for every input. -/
def gaussZ (s c : ℝ) : PMF ℤ :=
  if hs : 0 < s then
    PMF.normalize (fun x => ENNReal.ofReal (rhoC s c x))
      (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (rhoC_pos s c x).le) (summable_rhoC hs c)]
        exact (ENNReal.ofReal_pos.2 (rhoZ_pos hs c)).ne')
      (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (rhoC_pos s c x).le) (summable_rhoC hs c)]
        exact ENNReal.ofReal_ne_top)
  else PMF.pure 0

lemma gaussZ_apply {s : ℝ} (hs : 0 < s) (c : ℝ) (x : ℤ) :
    gaussZ s c x = ENNReal.ofReal (rhoC s c x / rhoZ s c) := by
  rw [gaussZ, dite_eq_left hs, PMF.normalize_apply,
    ← ENNReal.ofReal_tsum_of_nonneg (fun x => (rhoC_pos s c x).le) (summable_rhoC hs c),
    show (∑' n : ℤ, rhoC s c n) = rhoZ s c from rfl,
    ← ENNReal.ofReal_inv_of_pos (rhoZ_pos hs c), ← ENNReal.ofReal_mul (rhoC_pos s c x).le,
    div_eq_mul_inv]

lemma gaussZ_toReal {s : ℝ} (hs : 0 < s) (c : ℝ) (x : ℤ) :
    (gaussZ s c x).toReal = rhoC s c x / rhoZ s c := by
  rw [gaussZ_apply hs, ENNReal.toReal_ofReal (div_pos (rhoC_pos s c x) (rhoZ_pos hs c)).le]

end Falcon
