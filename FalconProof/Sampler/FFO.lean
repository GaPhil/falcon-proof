import FalconProof.Sampler.Klein
import FalconProof.Sampler.GSNorm

/-!
# The FFO sampler (Section F.3: Algorithm 3, Lemmas 21, 22, and the sandwich of Lemma 7)

On the tower `Q(0) = ℝ ⊂ Q(1) ⊂ ⋯` of `Sampler/Tower.lean`, with `n = 2^k`:

* `ffSampling` (**Algorithm 3**, Figure 4): `ffSampling(t, T)` for `t ∈ Q(k)²` and an `ffLDL` tree
  `T`. At the bottom level it is Klein's algorithm in dimension 2; at level `k + 1` it samples
  `z₁ = V⁻¹(ffSampling(V(t₁), T₁))`, sets `t'₀ = t₀ + L(t₁ - z₁)` and samples
  `z₀ = V⁻¹(ffSampling(V(t'₀), T₀))`.
* `lemma21` (**Lemma 21**): `B(z - t) = B̃(z - t')` for `t' = (t'₀, t₁)`.
* `lemma22` (**Lemma 22**): for a basis `B ∈ Q(k)^{ι×2}` (`PosDefB B`, so that `ffLDL(B†B)` is
  defined, `ldlOk_of_posDef`) with `T_B = ffLDL(B†B)`,
  `Pr[ffSampling(t, T_B) = z] = ρ_s(B(t - z)) / ∏_{i ∈ [2n]} ρ_{ŝ_i, t̂_i}(ℤ)`, where `ŝ_i, t̂_i`
  are the parameters of the `2n` one-dimensional Gaussians of the run that outputs `z` (`leafMass`).
  Here `ρ_s(x) = exp(-‖x‖₂²/(2s²))` with the ℓ₂ norm of the coefficient vector (`rhoQ`).
* `ffo_sandwiched` (**proof of Lemma 7**, the step "both distributions sum to one"): for
  `s ≥ η_ε(ℤ^{2n}) · ‖B‖_GS`, `ffSampling(·, T_B)` is sandwiched by `ρ_s(B(t - z))` with the
  constant `((1+ε/2n)/(1-ε/2n))^{2n}`. `‖B‖_GS = gsNormM B` is the Gram–Schmidt norm of the columns
  of `M_{2^k/1}(B)`; by `gs_leaves` the squared Gram–Schmidt norms are the leaves `D_i` of `T_B`,
  so `ŝ_i = s/√D_i ≥ s/‖B‖_GS`.

Lemma 7 and Corollary 1 themselves (`lemma7`, `cor1`) are in `Sampler/Preimage.lean`, for
`PreSmp(B, s, (c, 0))` and the coset Gaussian `D_{Λ(B)_{(c,0)}, s}` on `ℤ^{2n}`.

`Sandwiched.map` and `Sandwiched.comp` transport the sandwich along injective maps of the outputs
and along reparametrisations of the targets (used for `ffo_relErr`).
-/

open Real Finset

noncomputable section

namespace Falcon

/-! ### The Gaussian function on `Q(k)^ι` -/

section RhoQ

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- `ρ_s(x) = exp(-‖x‖₂²/(2s²))` for `x ∈ Q(k)^ι`, with the ℓ₂ norm of the coefficient vector. -/
def rhoQ (s : ℝ) (x : ι → Qd k) : ℝ := exp (-Qd.nrm x / (2 * s ^ 2))

lemma rhoQ_pos (s : ℝ) (x : ι → Qd k) : 0 < rhoQ s x := exp_pos _

/-- `ρ_s(V(y)) = ρ_s(y)`, since `V` is an isometry. -/
lemma rhoQ_Vvec (s : ℝ) (y : ι → Qd (k + 1)) : rhoQ s (Vvec y) = rhoQ s y := by
  rw [rhoQ, rhoQ, nrm_Vvec]

/-- `ρ_s(u + v) = ρ_s(u) ρ_s(v)` for `Σ_r u_r v_r† = 0` (the step of Lemma 17 used in Lemma 22). -/
lemma rhoQ_add_orth (s : ℝ) (u v : ι → Qd k) (h : ∑ r, u r * Qd.adj (v r) = 0) :
    rhoQ s (u + v) = rhoQ s u * rhoQ s v := by
  rw [rhoQ, rhoQ, rhoQ, Qd.nrm_add_orth u v h, ← Real.exp_add]
  congr 1
  ring

end RhoQ

/-! ### Algorithm 3 -/

/-- **Algorithm 3, `ffSampling(t, T)`.** -/
def ffSampling (s : ℝ) : (k : ℕ) → FFTree k → Qd k × Qd k → PMF (Rd k × Rd k)
  | 0, .leaf l d0 d1, t =>
    (gaussZ (s / √(Qd.toR d1)) (Qd.toR t.2)).bind fun z1 =>
      (gaussZ (s / √(Qd.toR d0)) (Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - z1))).map
        fun z0 => (Rd.ofZ z0, Rd.ofZ z1)
  | k + 1, .node L T0 T1, t =>
    (ffSampling s k T1 (fftV t.2)).bind fun z1 =>
      (ffSampling s k T0 (fftV (t.1 + L * (t.2 - Rd.cast (k + 1) (Rd.ofV z1))))).map
        fun z0 => (Rd.ofV z0, Rd.ofV z1)

/-- The product `∏_{i ∈ [2n]} ρ_{ŝ_i, t̂_i}(ℤ)` over the `2n` one-dimensional Gaussians of the run
of `ffSampling(t, T)` that outputs `z`. -/
def leafMass (s : ℝ) : (k : ℕ) → FFTree k → Qd k × Qd k → Rd k × Rd k → ℝ
  | 0, .leaf l d0 d1, t, z =>
    rhoZ (s / √(Qd.toR d1)) (Qd.toR t.2) *
      rhoZ (s / √(Qd.toR d0)) (Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - Rd.toZ z.2))
  | k + 1, .node L T0 T1, t, z =>
    leafMass s k T1 (fftV t.2) (Rd.toV z.2) *
      leafMass s k T0 (fftV (t.1 + L * (t.2 - Rd.cast (k + 1) z.2))) (Rd.toV z.1)

lemma bind_map_pair_apply {α β : Type} (P : PMF β) (Q : β → PMF α) (a : α) (b : β) :
    (P.bind fun y => (Q y).map fun x => (x, y)) (a, b) = P b * Q b a := by
  classical
  rw [PMF.bind_apply, tsum_eq_single b]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro x hx
      rw [ite_eq_right]
      intro h; exact hx (congrArg Prod.fst h).symm
  · intro y hy
    rw [PMF.map_apply]
    convert mul_zero (P y)
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    rw [ite_eq_right]
    intro h; exact hy (congrArg Prod.snd h).symm

lemma ffSampling_leaf_apply (s : ℝ) (l d0 d1 : Qd 0) (t : Qd 0 × Qd 0) (z : Rd 0 × Rd 0) :
    ffSampling s 0 (.leaf l d0 d1) t z =
      gaussZ (s / √(Qd.toR d1)) (Qd.toR t.2) (Rd.toZ z.2) *
        gaussZ (s / √(Qd.toR d0)) (Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - Rd.toZ z.2))
          (Rd.toZ z.1) :=
  bind_map_pair_apply _ _ z.1 z.2

lemma map_equiv_apply {α β : Type} (P : PMF α) (e : α ≃ β) (b : β) : P.map e b = P (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    rw [ite_eq_right]
    intro h; exact ha (by rw [h, Equiv.symm_apply_apply])

lemma ffSampling_node_apply (s : ℝ) {k : ℕ} (L : Qd (k + 1)) (T0 T1 : FFTree k)
    (t : Qd (k + 1) × Qd (k + 1)) (z : Rd (k + 1) × Rd (k + 1)) :
    ffSampling s (k + 1) (.node L T0 T1) t z =
      ffSampling s k T1 (fftV t.2) (Rd.toV z.2) *
        ffSampling s k T0 (fftV (t.1 + L * (t.2 - Rd.cast (k + 1) z.2))) (Rd.toV z.1) := by
  have e : ffSampling s (k + 1) (.node L T0 T1) t =
      ((ffSampling s k T1 (fftV t.2)).bind fun z1 =>
        (ffSampling s k T0 (fftV (t.1 + L * (t.2 - Rd.cast (k + 1) (Rd.ofV z1))))).map
          fun z0 => (z0, z1)).map ((Rd.equivV k).symm.prodCongr (Rd.equivV k).symm) := by
    rw [ffSampling, PMF.map_bind]
    congr 1
    funext z1
    rw [PMF.map_comp]
    rfl
  rw [e, map_equiv_apply, bind_map_pair_apply]
  rfl

/-! ### Lemmas 21 and 22 -/

section Lemma22

variable {ι : Type} [Fintype ι]

/-- **Lemma 21.** For `B = (b₀, b₁)` with Gram–Schmidt vectors `(b̃₀, b̃₁) = (b₀, b₁ - L b₀)` and
`t' = (t₀ + L(t₁ - z₁), t₁)`: `B(z - t) = B̃(z - t')`. -/
theorem lemma21 {k : ℕ} (B : (ι → Qd k) × (ι → Qd k)) (t z : Qd k × Qd k) :
    bmul B (z - t) = bmul (B.1, gs1 B) (z - (t.1 + ldlL (gram B) * (t.2 - z.2), t.2)) := by
  funext r
  simp only [bmul, gs1, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The base case of Lemma 22: `ffSampling` at the bottom level is `Klein` in dimension 2 for the
basis `B ∈ ℝ^{ι×2}`, and Lemma 19 gives its output distribution. -/
theorem lemma22_base {s : ℝ} (hs : 0 < s) (B : (ι → Qd 0) × (ι → Qd 0)) (hB : LDLOk 0 (gram B))
    (t : Qd 0 × Qd 0) (z : Rd 0 × Rd 0) :
    (ffSampling s 0 (ffLDL 0 (gram B)) t z).toReal =
      rhoQ s (bmul B (t - Rd.castP 0 z)) / leafMass s 0 (ffLDL 0 (gram B)) t z := by
  obtain ⟨hd0, hd1⟩ := hB
  have hu : IsUnit (gram B 0 0) := LDLOk.isUnit (k := 0) ⟨hd0, hd1⟩
  rw [ffLDL, ffSampling_leaf_apply, leafMass]
  set l := ldlL (gram B)
  -- Klein's data: `B = B̃ L` with `B̃ = (b₀, b₁ - l b₀)` and `L = [[1, l], [0, 1]]`
  set Bm : Matrix ι (Fin 2) ℝ := fun r j => Qd.toR (![B.1 r, B.2 r] j)
  set Btm : Matrix ι (Fin 2) ℝ := fun r j => Qd.toR (![B.1 r, gs1 B r] j)
  set Lm : Matrix (Fin 2) (Fin 2) ℝ := !![1, Qd.toR l; 0, 1]
  have hBL : Bm = Btm * Lm := by
    ext r j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> (simp [Bm, Btm, Lm, gs1, l]; try ring)
  have hL : UnitUpper Lm := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [Lm]
    · fin_cases i <;> fin_cases j <;> simp_all [Lm]
  have hcol0 : colSq Btm 0 = Qd.toR (gram B 0 0) := by
    simp only [colSq, Btm, gram_00, map_sum, map_mul, Qd.toR_adj]
    exact Finset.sum_congr rfl fun r _ => by simp [sq]
  have hcol1 : colSq Btm 1 = Qd.toR (ldlD1 (gram B)) := by
    rw [← gram_gs1 B hu]
    simp only [colSq, Btm, map_sum, map_mul, Qd.toR_adj]
    exact Finset.sum_congr rfl fun r _ => by simp [sq]
  have hpos : ∀ j, 0 < colSq Btm j := by
    intro j; fin_cases j
    · simpa [hcol0] using hd0
    · simpa [hcol1] using hd1
  have hO : OrthCols Btm := by
    have h := congrArg Qd.toR (gs_orth B hu)
    simp only [map_sum, map_mul, Qd.toR_adj, map_zero] at h
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [Btm] using h
    · simpa [Btm, mul_comm] using h
    · exact absurd rfl hij
  set tv : Fin 2 → ℝ := ![Qd.toR t.1, Qd.toR t.2]
  set zv : Fin 2 → ℤ := ![Rd.toZ z.1, Rd.toZ z.2]
  have htp0 : tPrime Lm tv zv 0 = Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - Rd.toZ z.2) := by
    simp [tPrime, Fin.sum_univ_two, Lm, tv, zv]
  have htp1 : tPrime Lm tv zv 1 = Qd.toR t.2 := by
    simp [tPrime, Fin.sum_univ_two, tv]
  -- the bottom level of `ffSampling` is `Klein_{B,s}` in dimension 2
  have hval : gaussZ (s / √(Qd.toR (ldlD1 (gram B)))) (Qd.toR t.2) (Rd.toZ z.2) *
      gaussZ (s / √(Qd.toR (gram B 0 0))) (Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - Rd.toZ z.2))
        (Rd.toZ z.1) = klein Btm Lm s tv zv := by
    rw [klein_apply, Fin.prod_univ_two, htp0, htp1, mul_comm]
    simp [sj, hcol0, hcol1, zv]
  rw [hval, lemma19 hs hBL hL hO hpos, Fin.prod_univ_two, htp0, htp1, mul_comm (rhoZ _ _)]
  simp only [sj, hcol0, hcol1]
  congr 1
  -- `ρ_s(B(t - z))` on `ℝ^ι` is `ρ_s` of the coefficient vector
  unfold rhoR rhoQ
  congr 3
  simp only [sqNorm, Qd.nrm, Qd.ip_zero_level, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Bm, tv, zv, bmul, Rd.castP, Rd.toR_cast, sq]
  ring

/-- Lemma 22 under the hypothesis that the decompositions of `ffLDL(B†B)` exist (`LDLOk`); this
is the induction over the tree. -/
theorem lemma22_ldl {s : ℝ} (hs : 0 < s) :
    ∀ (k : ℕ) {ι : Type} [Fintype ι] (B : (ι → Qd k) × (ι → Qd k)), LDLOk k (gram B) →
      ∀ (t : Qd k × Qd k) (z : Rd k × Rd k),
        (ffSampling s k (ffLDL k (gram B)) t z).toReal =
          rhoQ s (bmul B (t - Rd.castP k z)) / leafMass s k (ffLDL k (gram B)) t z
  | 0, _, _, B, hB, t, z => lemma22_base hs B hB t z
  | k + 1, ι, _, B, hB, t, z => by
    have hu := hB.1
    -- `T₀ = ffLDL(B̃₀†B̃₀)` and `T₁ = ffLDL(B̃₁†B̃₁)` for `B̃ᵢ = M(b̃ᵢ)`
    have h0 : fftM (gram B 0 0) = gram (Mcol B.1) := by rw [gram_Mcol, gram_00]
    have h1 : fftM (ldlD1 (gram B)) = gram (Mcol (gs1 B)) := by rw [gram_Mcol, gram_gs1 B hu]
    have hB0 : LDLOk k (gram (Mcol B.1)) := h0 ▸ hB.2.1
    have hB1 : LDLOk k (gram (Mcol (gs1 B))) := h1 ▸ hB.2.2
    rw [ffLDL, h0, h1, ffSampling_node_apply, ENNReal.toReal_mul,
      lemma22_ldl hs k (Mcol (gs1 B)) hB1, lemma22_ldl hs k (Mcol B.1) hB0, leafMass]
    set l := ldlL (gram B)
    set t'0 := t.1 + l * (t.2 - Rd.cast (k + 1) z.2)
    -- the targets of the recursive calls are `V(t₁ - z₁)` and `V(t'₀ - z₀)`
    have e1 : fftV t.2 - Rd.castP k (Rd.toV z.2) = fftV (t.2 - Rd.cast (k + 1) z.2) := rfl
    have e0 : fftV t'0 - Rd.castP k (Rd.toV z.1) = fftV (t'0 - Rd.cast (k + 1) z.1) := rfl
    rw [e1, e0, bmul_Mcol, bmul_Mcol, rhoQ_Vvec, rhoQ_Vvec, div_mul_div_comm, mul_comm (rhoQ s _),
      ← rhoQ_add_orth]
    · -- the sum is `B̃(t' - z) = B(t - z)` (Lemma 21)
      congr 2
      funext r
      have hr := congrFun (lemma21 B t (Rd.castP (k + 1) z)) r
      simp only [bmul, Rd.castP, Prod.fst_sub, Prod.snd_sub] at hr
      simp only [Pi.add_apply, bmul, Rd.castP, Prod.fst_sub, Prod.snd_sub, t'0, l]
      linear_combination hr
    · -- `(t'₀ - z₀) b̃₀` and `(t₁ - z₁) b̃₁` are orthogonal
      have h := gs_orth B hu
      calc ∑ r, (t'0 - Rd.cast (k + 1) z.1) * B.1 r *
            Qd.adj ((t.2 - Rd.cast (k + 1) z.2) * gs1 B r)
          = (t'0 - Rd.cast (k + 1) z.1) * Qd.adj (t.2 - Rd.cast (k + 1) z.2) *
              ∑ r, B.1 r * Qd.adj (gs1 B r) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
        _ = 0 := by rw [h, mul_zero]

/-- **Lemma 22 (output distribution of `ffSampling`).** For every basis `B ∈ Q(k)^{ι×2}`
(`B†B` positive definite), every `t ∈ Q(k)²` and `z ∈ R(k)²`,
`Pr[ffSampling(t, T_B) = z] = ρ_s(B(t - z)) / ∏_{i ∈ [2n]} ρ_{ŝ_i, t̂_i}(ℤ)` with
`T_B = ffLDL(B†B)`. -/
theorem lemma22 {s : ℝ} (hs : 0 < s) (k : ℕ) (B : (ι → Qd k) × (ι → Qd k)) (hB : PosDefB B)
    (t : Qd k × Qd k) (z : Rd k × Rd k) :
    (ffSampling s k (ffLDL k (gram B)) t z).toReal =
      rhoQ s (bmul B (t - Rd.castP k z)) / leafMass s k (ffLDL k (gram B)) t z :=
  lemma22_ldl hs k B (ldlOk_of_posDef k B hB) t z

end Lemma22

/-! ### The sandwich in the proof of Lemma 7 -/

/-- `∏_{i ∈ [2n]} ρ_{ŝ_i}(ℤ)`, the product of the leaf masses at centre `0`. -/
def leafMass0 (s : ℝ) : (k : ℕ) → FFTree k → ℝ
  | 0, .leaf _ d0 d1 => rhoZ (s / √(Qd.toR d1)) 0 * rhoZ (s / √(Qd.toR d0)) 0
  | k + 1, .node _ T0 T1 => leafMass0 s k T1 * leafMass0 s k T0

/-- If every leaf parameter `ŝ = s/√D` satisfies `ρ_{ŝ, c}(ℤ) ∈ [θ, 1] · ρ_ŝ(ℤ)` with
`θ = (1-e)/(1+e)`, then `θ^{2n} ∏ ρ_{ŝ_i}(ℤ) ≤ ∏ ρ_{ŝ_i, t̂_i}(ℤ) ≤ ∏ ρ_{ŝ_i}(ℤ)`
(one factor per leaf). -/
lemma leafMass_bounds {s e g : ℝ} (hs : 0 < s) (he : 0 ≤ e) (he1 : e < 1)
    (hsm : ∀ d : ℝ, 0 < d → √d ≤ g → ∀ c, (1 - e) / (1 + e) * rhoZ (s / √d) 0 ≤ rhoZ (s / √d) c ∧
      rhoZ (s / √d) c ≤ rhoZ (s / √d) 0) :
    ∀ (k : ℕ) (T : FFTree k), (∀ col, 0 < leaves k T col ∧ √(leaves k T col) ≤ g) → ∀ t z,
      0 < leafMass0 s k T ∧
        ((1 - e) / (1 + e)) ^ (2 * 2 ^ k) * leafMass0 s k T ≤ leafMass s k T t z ∧
        leafMass s k T t z ≤ leafMass0 s k T
  | 0, .leaf l d0 d1, hP, t, z => by
    have hθ : 0 < (1 - e) / (1 + e) := div_pos (by linarith) (by linarith)
    obtain ⟨hP0, hg0⟩ := hP (pc 0 (0, 0))
    obtain ⟨hP1, hg1⟩ := hP (pc 0 (1, 0))
    simp only [leaves_leaf, Matrix.cons_val_zero, Matrix.cons_val_one] at hP0 hg0 hP1 hg1
    have p0 := rhoZ_pos (div_pos hs (Real.sqrt_pos.2 hP0)) 0
    have p1 := rhoZ_pos (div_pos hs (Real.sqrt_pos.2 hP1)) 0
    obtain ⟨a0, b0⟩ := hsm _ hP0 hg0 (Qd.toR t.1 + Qd.toR l * (Qd.toR t.2 - Rd.toZ z.2))
    obtain ⟨a1, b1⟩ := hsm _ hP1 hg1 (Qd.toR t.2)
    simp only [leafMass0, leafMass]
    refine ⟨mul_pos p1 p0, ?_, mul_le_mul b1 b0 (rhoZ_pos (div_pos hs (Real.sqrt_pos.2 hP0)) _).le
      p1.le⟩
    calc ((1 - e) / (1 + e)) ^ (2 * 2 ^ 0) * (rhoZ (s / √(Qd.toR d1)) 0 * rhoZ (s / √(Qd.toR d0)) 0)
        = ((1 - e) / (1 + e) * rhoZ (s / √(Qd.toR d1)) 0) *
            ((1 - e) / (1 + e) * rhoZ (s / √(Qd.toR d0)) 0) := by ring
      _ ≤ _ := mul_le_mul a1 a0 (mul_nonneg hθ.le p0.le)
          (rhoZ_pos (div_pos hs (Real.sqrt_pos.2 hP1)) _).le
  | k + 1, .node L T0 T1, hP, t, z => by
    have hθ : 0 < (1 - e) / (1 + e) := div_pos (by linarith) (by linarith)
    have hP' : ∀ c e, 0 < leaves k (![T0, T1] c) e ∧ √(leaves k (![T0, T1] c) e) ≤ g :=
      fun c e => by rw [← leaves_node L]; exact hP _
    obtain ⟨q0, l0, u0⟩ := leafMass_bounds hs he he1 hsm k T0 (hP' 0)
      (fftV (t.1 + L * (t.2 - Rd.cast (k + 1) z.2))) (Rd.toV z.1)
    obtain ⟨q1, l1, u1⟩ := leafMass_bounds hs he he1 hsm k T1 (hP' 1) (fftV t.2) (Rd.toV z.2)
    simp only [leafMass0, leafMass]
    refine ⟨mul_pos q1 q0, ?_, mul_le_mul u1 u0 (by nlinarith [pow_pos hθ (2 * 2 ^ k)]) q1.le⟩
    calc ((1 - e) / (1 + e)) ^ (2 * 2 ^ (k + 1)) * (leafMass0 s k T1 * leafMass0 s k T0)
        = (((1 - e) / (1 + e)) ^ (2 * 2 ^ k) * leafMass0 s k T1) *
            (((1 - e) / (1 + e)) ^ (2 * 2 ^ k) * leafMass0 s k T0) := by ring
      _ ≤ _ := mul_le_mul l1 l0 (mul_nonneg (pow_pos hθ _).le q0.le)
          (by nlinarith [pow_pos hθ (2 * 2 ^ k)])

section Lemma7

variable {ι : Type} [Fintype ι]

/-- **Proof of Lemma 7, sandwich.** With `N = 2n = 2 · 2^k`: if `s ≥ η_ε(ℤ^N) · ‖B‖_GS`, then
`ffSampling(·, T_B)` is sandwiched by `ρ_s(B(t - z))` with `A = 1/∏ ρ_{ŝ_i}(ℤ)` and
`M = ((1+ε/N)/(1-ε/N))^N`. Every leaf has `ŝ = s/√D ≥ s/‖B‖_GS ≥ η_ε(ℤ^N) ≥ η_{ε/N}(ℤ)`
(`lemma20_hη`), so [MR04, Lemma 4.4] (`mr04_lemma44`) bounds each `ρ_{ŝ, t̂}(ℤ)`. -/
theorem ffo_sandwiched {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hε1 : ε < 1 / 4) (k : ℕ)
    (B : (ι → Qd k) × (ι → Qd k)) (hB : PosDefB B)
    (hsη : smoothingZn (Fin (2 * 2 ^ k)) ε * gsNormM B ≤ s) :
    Sandwiched (ffSampling s k (ffLDL k (gram B))) (fun t z => rhoQ s (bmul B (t - Rd.castP k z)))
      (1 / leafMass0 s k (ffLDL k (gram B)))
      (((1 + ε / ((2 * 2 ^ k : ℕ) : ℝ)) / (1 - ε / ((2 * 2 ^ k : ℕ) : ℝ))) ^ (2 * 2 ^ k)) := by
  set N := 2 * 2 ^ k
  have hN : 2 ≤ N := by simp only [N]; have := Nat.one_le_two_pow (n := k); omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have he : 0 ≤ ε / N := div_nonneg hε.le hN0.le
  have he1 : ε / N < 1 := eps_div_lt_one hε1 hN
  -- every leaf has `ŝ = s/√D ≥ s/‖B‖_GS ≥ η_ε(ℤ^N) ≥ η_{ε/N}(ℤ)`
  have hsm : ∀ d : ℝ, 0 < d → √d ≤ gsNormM B → ∀ c,
      (1 - ε / N) / (1 + ε / N) * rhoZ (s / √d) 0 ≤ rhoZ (s / √d) c ∧
        rhoZ (s / √d) c ≤ rhoZ (s / √d) 0 := by
    intro d hd hdg
    have hsd : 0 < s / √d := div_pos hs (Real.sqrt_pos.2 hd)
    have h1 : smoothingZn (Fin N) ε ≤ s / √d := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hd)]
      exact (mul_le_mul_of_nonneg_left hdg (smoothingZn_nonneg ε)).trans hsη
    exact mr04_lemma44 hsd (div_pos hε hN0) (lemma20_hη (by omega) hε _ hsd h1)
  have hθ : 0 < (1 - ε / N) / (1 + ε / N) := div_pos (by linarith) (by linarith)
  have hb := leafMass_bounds hs he he1 hsm k (ffLDL k (gram B)) fun col =>
    ⟨leaves_pos k _ (ldlOk_of_posDef k B hB) col, sqrt_leaves_le B hB col⟩
  obtain ⟨hpos, -, -⟩ := hb 0 (0, 0)
  refine ⟨fun t z => (rhoQ_pos _ _).le, one_div_pos.2 hpos, one_le_pow_ratio he he1 N,
    fun t z => ?_⟩
  obtain ⟨-, hlo, hhi⟩ := hb t z
  rw [lemma22 hs k B hB, ← inv_pow_ratio]
  exact div_sandwich (rhoQ_pos _ _).le hpos (pow_pos hθ N) hlo hhi

end Lemma7

/-! ### Transport of the sandwich along maps -/

/-- Reparametrising the targets keeps a family sandwiched. -/
theorem Sandwiched.comp {T T' Z : Type} {S : T → PMF Z} {w : T → Z → ℝ} {A M : ℝ}
    (h : Sandwiched S w A M) (τ : T' → T) :
    Sandwiched (fun c => S (τ c)) (fun c => w (τ c)) A M :=
  ⟨fun c => h.1 (τ c), h.2.1, h.2.2.1, fun c => h.2.2.2 (τ c)⟩

/-- Mapping the outputs along injective maps `e t` keeps a family sandwiched, for weights `w'` that
agree with `w` on the image of `e t` and vanish outside it. -/
theorem Sandwiched.map {T Z Y : Type} {S : T → PMF Z} {w : T → Z → ℝ} {A M : ℝ}
    (h : Sandwiched S w A M) (e : T → Z → Y) (he : ∀ t, Function.Injective (e t))
    (w' : T → Y → ℝ) (hw' : ∀ t z, w' t (e t z) = w t z)
    (hw0 : ∀ t y, (∀ z, e t z ≠ y) → w' t y = 0) :
    Sandwiched (fun t => (S t).map (e t)) w' A M := by
  classical
  obtain ⟨hw, hA, hM, hb⟩ := h
  have happ : ∀ t z, ((S t).map (e t)) (e t z) = S t z := fun t z => by
    rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'
      rw [ite_eq_right]
      intro h; exact hz' (he t h).symm
  have happ0 : ∀ t y, (∀ z, e t z ≠ y) → ((S t).map (e t)) y = 0 := fun t y hy => by
    rw [PMF.map_apply]
    exact ENNReal.tsum_eq_zero.2 fun z => by rw [ite_eq_right]; exact fun h => hy z h.symm
  refine ⟨fun t y => ?_, hA, hM, fun t y => ?_⟩
  · by_cases hy : ∃ z, e t z = y
    · obtain ⟨z, rfl⟩ := hy; rw [hw']; exact hw t z
    · rw [hw0 t y fun z hz => hy ⟨z, hz⟩]
  · by_cases hy : ∃ z, e t z = y
    · obtain ⟨z, rfl⟩ := hy; rw [hw', happ]; exact hb t z
    · have h0 : ∀ z, e t z ≠ y := fun z hz => hy ⟨z, hz⟩
      rw [hw0 t y h0, happ0 t y h0]
      simp

end Falcon
