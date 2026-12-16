import FalconProof.Params.Table3
import FalconProof.Lattice.NTRU
import FalconProof.Instance.Lemma3
import FalconProof.Sampler.FFO
import FalconProof.Sampler.Preimage

/-!
# CoreFalcon⁺ with the paper's concrete objects

The abstract scheme of `Falcon/Scheme.lean` instantiated with
* `R_q = ℤ_q[X]/(Xⁿ + 1)` (`Rq n q`), public keys `h ∈ R_q`, RO values `c ∈ R_q`;
* preimages `(s₁, s₂) ∈ ℤⁿ × ℤⁿ` and `f_h(s₁, s₂) = s₁ + h·s₂ mod q` (`ntruEval`);
* the Gaussian `D_{R,s} × D_{R,s}` on `ℤ^{2n}` (`gaussPMF`);
* `‖(s₁, s₂)‖₂ ≤ β` (`short`) and `comp(h, c, s₂) = (c − s₂·h, s₂)`.

The trapdoor generator and the preimage sampler stay parameters (Lemma 3 for `TpdGen` is a
hypothesis, proved for `falconTpdGen` in `Instance/TpdGen.lean`; the FFO sampler is formalised
in `Sampler/`).

* `latGauss_fibre_eq_dLat`: `ρ_s` restricted to the coset `f_h⁻¹(c)` and normalised is `D_{Λ_c}`.
* `falcon`: the instantiated scheme.
-/

open scoped ENNReal
open Real Finset

noncomputable section

namespace Falcon

/-! ### The Gaussian `D_{ℤ^ι, s}` as a `PMF` -/

section Gauss

variable {ι : Type} [Fintype ι] {s : ℝ}

/-- `D_{ℤ^ι, s}`: the discrete Gaussian with weights `ρ_s(x)`. -/
def gaussPMF (hs : 0 < s) : PMF (ι → ℤ) :=
  PMF.normalize (fun x => ENNReal.ofReal (rho s x))
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (rho_pos s x).le) (summable_rho hs)]
      exact (ENNReal.ofReal_pos.2 (tsum_rho_pos hs)).ne')
    (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (rho_pos s x).le) (summable_rho hs)]
      exact ENNReal.ofReal_ne_top)

lemma gaussPMF_apply (hs : 0 < s) (x : ι → ℤ) :
    gaussPMF hs x = ENNReal.ofReal (rho s x / ∑' y : ι → ℤ, rho s y) := by
  rw [gaussPMF, PMF.normalize_apply,
    ← ENNReal.ofReal_tsum_of_nonneg (fun x => (rho_pos s x).le) (summable_rho hs),
    ← ENNReal.ofReal_inv_of_pos (tsum_rho_pos hs), ← ENNReal.ofReal_mul (rho_pos s x).le,
    div_eq_mul_inv]

/-- The law of `f(e)` for `e ← D_{ℤ^ι, s}` is the syndrome distribution of `Lattice/`. -/
lemma gaussPMF_map_toReal {G : Type} [Fintype G] [DecidableEq G] (hs : 0 < s)
    (f : (ι → ℤ) → G) (u : G) :
    ((gaussPMF hs).map f u).toReal = syndromeDist hs f u := by
  rw [syndromeDist_apply, PMF.map_apply, ENNReal.tsum_toReal_eq (fun x => by
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top), fibreMass, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  by_cases h : f x = u
  · rw [if_pos h.symm, if_pos h, gaussPMF_apply, ENNReal.toReal_ofReal
      (div_nonneg (rho_pos s x).le (tsum_rho_pos hs).le)]
  · rw [if_neg (Ne.symm h), if_neg h, ENNReal.toReal_zero, zero_div]

end Gauss

/-! ### The relative error of `Q_h` (proof of Corollary 2) -/

section NTRU

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

lemma card_Rq : (Fintype.card (Rq n q) : ℝ) = (q : ℝ) ^ n := by
  rw [Fintype.card_congr (coeffBasis n (ZMod q)).equivFun.toEquiv, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast; rfl

/-- The identity block of `A = [I | A(h)]` makes `f_h` surjective. -/
lemma ntruEval_surj (h : Rq n q) : Function.Surjective (ntruEval n q h) := by
  set e := (coeffBasis n (ZMod q)).equivFun.toEquiv
  intro c
  refine ⟨Sum.elim (fun i => ((e c i).val : ℤ)) 0, e.injective ?_⟩
  change (coeffBasis n (ZMod q)).equivFun _ = _
  rw [equivFun_ntruEval]
  funext i
  simp [synd, ntruMat, Matrix.fromCols_mulVec, Function.comp_def, e]
  exact congrFun (Matrix.mulVec_zero _) i

end NTRU

/-! ### The concrete scheme -/

section Scheme

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

/-- Coefficients of `c ∈ R_q` as integers, each the centred representative in `(-q/2, q/2]`, as
in Falcon. -/
def liftRq (c : Rq n q) : Fin n → ℤ := fun i => ((coeffBasis n (ZMod q)).equivFun c i).valMinAbs

lemma coeffEmb_liftRq (c : Rq n q) : coeffEmb n q (liftRq n q c) = c := by
  simp [coeffEmb, liftRq, ZMod.coe_valMinAbs]

instance : Inhabited (Rq n q) := ⟨0⟩

/-- `f_h(c − s₂·h, s₂) = c`, with `c − s₂·h` lifted to `ℤⁿ` by centred representatives. -/
lemma ntruEval_comp (h c : Rq n q) (t : Fin n → ℤ) :
    ntruEval n q h (Sum.elim (liftRq n q (c - h * coeffEmb n q t)) t) = c := by
  have h1 : (Sum.elim (liftRq n q (c - h * coeffEmb n q t)) t : Fin n ⊕ Fin n → ℤ) ∘ Sum.inl =
      liftRq n q (c - h * coeffEmb n q t) := rfl
  have h2 : (Sum.elim (liftRq n q (c - h * coeffEmb n q t)) t : Fin n ⊕ Fin n → ℤ) ∘ Sum.inr =
      t := rfl
  rw [ntruEval, h1, h2, coeffEmb_liftRq]
  ring

open Classical in
/-- **CoreFalcon⁺ over `R_q = ℤ_q[X]/(Xⁿ + 1)`**, with trapdoor generator `gen` and preimage
sampler `preSmp`, Gaussian parameter `s` and norm bound `β`. -/
def falcon (SK M Salt : Type) (β s : ℝ) (hs : 0 < s) (gen : PMF (SK × Rq n q))
    (preSmp : SK → Rq n q → PMF (Fin n ⊕ Fin n → ℤ)) :
    Scheme SK (Rq n q) M Salt (Rq n q) (Fin n ⊕ Fin n → ℤ) (Fin n → ℤ) where
  gen := gen
  f := ntruEval n q
  short := fun v => decide (∑ i, ((v i : ℤ) : ℝ) ^ 2 ≤ β ^ 2)
  proj := fun v => v ∘ Sum.inr
  comp := fun h c t => Sum.elim (liftRq n q (c - h * coeffEmb n q t)) t
  preSmp := preSmp
  gauss := gaussPMF hs
  f_comp := ntruEval_comp n q
  proj_comp := fun _ _ _ => rfl

/-! ### The target of the preimage sampler is `D_{Λ_c}` -/

/-- **`D_{Λ_c}` as a normalised weight.** The Gaussian weight `ρ_s` restricted to the coset
`f_h⁻¹(c)`, normalised, is `D_{Λ_c}` of the instantiated scheme (the Gaussian `D_{R,s}²`
conditioned on `f_h(v) = c`). -/
theorem latGauss_fibre_eq_dLat (SK M Salt : Type) (β s : ℝ) (hs : 0 < s) (gen : PMF (SK × Rq n q))
    (preSmp : SK → Rq n q → PMF (Fin n ⊕ Fin n → ℤ)) (h c : Rq n q) :
    latGauss (fun v => if ntruEval n q h v = c then rho s v else 0) =
      (falcon n q SK M Salt β s hs gen preSmp).dLat h c := by
  classical
  set w : (Fin n ⊕ Fin n → ℤ) → ℝ := fun v => if ntruEval n q h v = c then rho s v else 0
  have hw : ∀ v, 0 ≤ w v := fun v => by simp only [w]; split_ifs <;> simp [(rho_pos s v).le]
  have hS : Summable w := summable_fibre hs _ c
  obtain ⟨v₀, hv₀⟩ := ntruEval_surj n q h c
  have hW : 0 < ∑' v, w v := hS.tsum_pos hw v₀ (by simp [w, hv₀, rho_pos])
  have hZ := tsum_rho_pos (ι := Fin n ⊕ Fin n) hs
  -- `G(f_h⁻¹(c)) = ρ_s(f_h⁻¹(c)) / ρ_s(ℤ^{2n})`, which is not `0`
  have hmap : ((gaussPMF hs).map (ntruEval n q h)) c =
      ENNReal.ofReal ((∑' v, w v) / ∑' y : Fin n ⊕ Fin n → ℤ, rho s y) := by
    rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ c), gaussPMF_map_toReal, syndromeDist_apply]
    rfl
  have hne : ((gaussPMF hs).map (ntruEval n q h)) c ≠ 0 := by
    rw [hmap]; exact (ENNReal.ofReal_pos.2 (div_pos hW hZ)).ne'
  refine PMF.ext fun v => ?_
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ v),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top ((falcon n q SK M Salt β s hs gen preSmp).dLat h c) v)]
  congr 1
  rw [latGauss_toReal hw hS hW]
  change _ = (condFib (gaussPMF hs) (ntruEval n q h) c v).toReal
  rw [condFib, dif_neg hne, PMF.normalize_apply, ← PMF.map_apply, hmap, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (div_nonneg hW.le hZ.le)]
  by_cases hv : ntruEval n q h v = c
  · rw [if_pos hv.symm, gaussPMF_apply, ENNReal.toReal_ofReal (div_nonneg (rho_pos s v).le hZ.le)]
    simp only [w, if_pos hv]
    field_simp
  · rw [if_neg (Ne.symm hv)]
    simp [w, hv]

/-- The integer lift of `c ∈ R_q` to `R = ℤ[X]/(Xⁿ + 1)`, with centred coefficients. -/
def liftRz (c : Rq n q) : Rz n := (coeffZ n).symm (liftRq n q c)

lemma redq_liftRz (c : Rq n q) : redq n q (liftRz n q c) = c := by
  rw [liftRz, redq_coeffZ_symm, coeffEmb_liftRq]

/-- **The range of the coset map, from Lemma 3.** If `e_c(z) = (c̃, 0) − B_{f,g}·φ(z)` for a
surjective parametrisation `φ` of `R²` and Lemma 3 holds for `B_{f,g}` and a lift `h̃` of `h`,
then the range of `e_c` is the coset `f_h⁻¹(c)`. -/
theorem range_e_of_lemma3 (h : Rq n q) (ht : Rz n) (hht : redq n q ht = h) (f g F G : Rz n)
    (hL3 : Lemma3 n q ht f g F G) {Z : Type} (φ : Z → Fin 2 → Rz n)
    (hφ : Function.Surjective φ) (e : Rq n q → Z → (Fin n ⊕ Fin n → ℤ))
    (he : ∀ c z, e c z = coeffV n (![liftRz n q c, 0] - (Bfg n f g F G).mulVec (φ z)))
    (c : Rq n q) : Set.range (e c) = ntruEval n q h ⁻¹' {c} := by
  have : e c = (fun z : Fin 2 → Rz n => coeffV n (![liftRz n q c, 0] - (Bfg n f g F G).mulVec z))
      ∘ φ := funext (he c)
  rw [this, hφ.range_comp, range_coset_of_lemma3 n q ht f g F G hL3, hht, redq_liftRz]

/-! ### `D_{Λ_c}` is the discrete Gaussian on the lattice coset; Claim 5 -/

/-- `Λ(B)` in the coefficient embedding. -/
def latticeV (B : Matrix (Fin 2) (Fin 2) (Rz n)) : Set (Fin n ⊕ Fin n → ℤ) :=
  coeffV n '' latticeOf n B

omit [NeZero q] [Fact (1 < q)] in
lemma coeffV_sub (w w' : Fin 2 → Rz n) : coeffV n (w - w') = coeffV n w - coeffV n w' := by
  funext x
  rcases x with i | i <;> simp [coeffV]

/-- With Lemma 3, `x ∈ Λ(B_{f,g}) + (c̃, 0)` if and only if `f_h(x) = c`. -/
lemma mem_coset_iff (ht f g F G : Rz n) (hL3 : Lemma3 n q ht f g F G) (c : Rq n q)
    (x : Fin n ⊕ Fin n → ℤ) :
    x - coeffV n ![liftRz n q c, 0] ∈ latticeV n (Bfg n f g F G) ↔
      ntruEval n q (redq n q ht) x = c := by
  obtain ⟨w, rfl⟩ := (coeffV_bijective n).2 x
  rw [← coeffV_sub, latticeV, (coeffV_bijective n).1.mem_set_image, ← hL3, latticeOf_Bh,
    Set.mem_setOf_eq, ntruEval_coeffV]
  simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_zero,
    redq_liftRz]
  constructor
  · intro hc; linear_combination hc
  · intro hc; linear_combination hc

/-- **`D_{Λ(B)_{(c,0)},s}` of the paper is `D_{Λ_c}` of the instance.** For the trapdoor basis
`B = B_{f,g}` of Lemma 3, the discrete Gaussian on the coset `Λ(B) + (c, 0)` is the instance's
`dLat h c`, the Gaussian `D_{R,s}²` conditioned on `s₁ + s₂·h = c`. -/
theorem discGaussCoset_eq_dLat (SK M Salt : Type) (β s : ℝ) (hs : 0 < s)
    (gen : PMF (SK × Rq n q)) (preSmp : SK → Rq n q → PMF (Fin n ⊕ Fin n → ℤ))
    (ht f g F G : Rz n) (hL3 : Lemma3 n q ht f g F G) (c : Rq n q) :
    discGaussCoset n s (latticeV n (Bfg n f g F G)) (coeffV n ![liftRz n q c, 0]) =
      (falcon n q SK M Salt β s hs gen preSmp).dLat (redq n q ht) c := by
  classical
  rw [← latGauss_fibre_eq_dLat n q SK M Salt β s hs gen preSmp (redq n q ht) c, discGaussCoset]
  congr 1
  funext x
  by_cases hx : ntruEval n q (redq n q ht) x = c
  · rw [if_pos ((mem_coset_iff n q ht f g F G hL3 c x).2 hx), if_pos hx]
  · rw [if_neg (fun h => hx ((mem_coset_iff n q ht f g F G hL3 c x).1 h)), if_neg hx]

end Scheme

end Falcon
