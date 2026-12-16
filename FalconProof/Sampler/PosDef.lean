import FalconProof.Sampler.Coeff

/-!
# `ffLDL(B†B)` is defined for every basis `B`

Algorithm 2 requires `Q = B†B` to be positive definite. For a basis `B = (b₀, b₁) ∈ Q(k)^{ι×2}`
this means `‖Bx‖₂ > 0` for every `x ∈ Q(k)² ∖ {0}` (`PosDefB`), with the coefficient ℓ₂ norm;
equivalently, the columns of `M_{2^k/1}(B)` are linearly independent over `ℝ`.

* `isUnit_of_mul_eq_zero`: an element of `Q(k)` that is not a zero divisor is a unit
  (`Q(k) ≅ ℝ[X]/(X^{2^k}+1)` has finite dimension over `ℝ`).
* `posDef_isUnit`: `D₀₀ = b₀†b₀` is a unit.
* `posDef_Mcol_fst`, `posDef_Mcol_gs1`: `M(b̃₀)` and `M(b̃₁)` are again positive definite.
* `ldlOk_of_posDef`: hence every `LDL†` decomposition of the recursion `ffLDL(B†B)` exists and its
  leaves are positive (`LDLOk`).
-/

open Finset

noncomputable section

namespace Falcon

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- `B†B` is positive definite: `‖Bx‖₂² > 0` for all `x ≠ 0`. -/
def PosDefB (B : (ι → Qd k) × (ι → Qd k)) : Prop :=
  ∀ x : Qd k × Qd k, x ≠ 0 → 0 < Qd.nrm (bmul B x)

/-- An element of `Q(k)` that is not a zero divisor is a unit. -/
lemma isUnit_of_mul_eq_zero (g : Qd k) (h : ∀ y : Qd k, y * g = 0 → y = 0) : IsUnit g := by
  set e := Qd.toPoly k
  have : Module.Finite ℝ (PolyQ ℝ k) := (ntruPoly_monic (2 ^ k) ℝ).finite_adjoinRoot
  have hinj : Function.Injective (LinearMap.mulRight ℝ (e g)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [LinearMap.mulRight_apply] at hy
    have := h (e.symm y) (by rw [← e.symm_apply_apply g, ← map_mul, hy, map_zero])
    simpa using congrArg e this
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj 1
  rw [LinearMap.mulRight_apply] at hy
  have hu : IsUnit (e g) := isUnit_iff_exists_inv.2 ⟨y, by rw [mul_comm, hy]⟩
  simpa using hu.map e.symm

/-- `‖y u‖₂² = ct(y y† Σ_r u_r u_r†)`. -/
lemma nrm_smul (y : Qd k) (u : ι → Qd k) :
    Qd.nrm (fun r => y * u r) = Qd.ct (y * Qd.adj y * ∑ r, Qd.adj (u r) * u r) := by
  rw [Qd.nrm, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => by
    unfold Qd.ip; congr 1; rw [map_mul Qd.adj]; ring

omit [Fintype ι] in
lemma bmul_fst_zero (B : (ι → Qd k) × (ι → Qd k)) (y : Qd k) :
    bmul B (y, 0) = fun r => y * B.1 r := by
  funext r; simp [bmul]

/-- **`D₀₀ = b₀†b₀` is a unit** for positive definite `B†B`. -/
lemma posDef_isUnit {B : (ι → Qd k) × (ι → Qd k)} (hB : PosDefB B) : IsUnit (gram B 0 0) := by
  refine isUnit_of_mul_eq_zero _ fun y hy => ?_
  by_contra hne
  have h := hB (y, 0) (fun e => hne (congrArg Prod.fst e))
  rw [bmul_fst_zero, nrm_smul] at h
  have e : y * Qd.adj y * ∑ r, Qd.adj (B.1 r) * B.1 r = 0 := by
    rw [← gram_00, mul_right_comm, hy, zero_mul]
  rw [e, map_zero] at h
  exact lt_irrefl _ h

lemma mk_ne_zero {a b : Qd k} (h : (a, b) ≠ 0) : Qd.mk a b ≠ 0 := fun e =>
  h (Prod.ext (congrArg Qd.re e) (congrArg Qd.im e))

lemma fftV_mk (a b : Qd k) : fftV (Qd.mk a b) = (a, b) := rfl

/-- `M(b₀)` is positive definite. -/
lemma posDef_Mcol_fst {B : (ι → Qd (k + 1)) × (ι → Qd (k + 1))} (hB : PosDefB B) :
    PosDefB (Mcol B.1) := by
  rintro ⟨a, b⟩ hx
  rw [← fftV_mk, bmul_Mcol, nrm_Vvec, ← bmul_fst_zero]
  exact hB _ fun e => mk_ne_zero hx (congrArg Prod.fst e)

/-- `M(b̃₁)` is positive definite: `y b̃₁ = B(-y L, y)`. -/
lemma posDef_Mcol_gs1 {B : (ι → Qd (k + 1)) × (ι → Qd (k + 1))} (hB : PosDefB B) :
    PosDefB (Mcol (gs1 B)) := by
  rintro ⟨a, b⟩ hx
  rw [← fftV_mk, bmul_Mcol, nrm_Vvec]
  have e : (fun r => Qd.mk a b * gs1 B r) =
      bmul B (-(Qd.mk a b * ldlL (gram B)), Qd.mk a b) := by
    funext r; simp only [gs1, bmul]; ring
  rw [e]
  exact hB _ fun e => mk_ne_zero hx (congrArg Prod.snd e)

/-- `Σ_r b_r† b_r` at the bottom level is `‖b‖₂²`. -/
lemma toR_gram_self (u : ι → Qd 0) : Qd.toR (∑ r, Qd.adj (u r) * u r) = Qd.nrm u := by
  rw [Qd.nrm, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [Qd.ip_zero_level, map_mul, Qd.toR_adj]

/-- **`ffLDL(B†B)` is defined for every basis**: positive definiteness of `B†B` gives `LDLOk`. -/
theorem ldlOk_of_posDef : ∀ (k : ℕ) {ι : Type} [Fintype ι] (B : (ι → Qd k) × (ι → Qd k)),
    PosDefB B → LDLOk k (gram B)
  | 0, ι, _, B, hB => by
    have hu := posDef_isUnit hB
    refine ⟨?_, ?_⟩
    · rw [gram_00, toR_gram_self, show B.1 = bmul B (1, 0) from by funext r; simp [bmul]]
      exact hB _ fun e => by have := congrArg (fun p => Qd.toR p.1) e; simp at this
    · rw [← gram_gs1 B hu, toR_gram_self]
      have e : gs1 B = bmul B (-ldlL (gram B), 1) := by
        funext r; simp only [gs1, bmul]; ring
      rw [e]
      exact hB _ fun e => by have := congrArg (fun p => Qd.toR p.2) e; simp at this
  | k + 1, ι, _, B, hB => by
    have hu := posDef_isUnit hB
    refine ⟨hu, ?_, ?_⟩
    · rw [gram_00, ← gram_Mcol]
      exact ldlOk_of_posDef k _ (posDef_Mcol_fst hB)
    · rw [← gram_gs1 B hu, ← gram_Mcol]
      exact ldlOk_of_posDef k _ (posDef_Mcol_gs1 hB)

end Falcon
