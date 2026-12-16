import FalconProof.Cited.Lemma5Coset
import FalconProof.Lattice.NTRU

/-!
# The `q`-ary lattice `Λ⊥(A)`, `ℤ^ι`, and Lemma 2 for the cosets of `Λ⊥(A)`

For `A ∈ ℤ_q^{n×ι}`, `qaryLat A = Λ⊥(A) = {x ∈ ℤ^ι : A x ≡ 0 mod q}` as a full-rank lattice in
`ℝ^ι`, and `zLat ι = ℤ^ι`.

* `covolume_zLat`: `det(ℤ^ι) = 1`; `covolume_qaryLat`: `det(Λ⊥(A)) = q^n` when the columns of `A`
  generate `ℤ_q^n`.
* `fibreMass_eq_qary`: the fibre of `x ↦ A x mod q` over `A t` is `Λ⊥(A) + t`, so
  `fibreMass (synd A) s (synd A t) = ρ_s(Λ⊥(A) + t)`.
* `tail_qary_lemma2`: Lemma 2 for the coset `Λ⊥(A) + t`: for `z ← D_{Λ⊥(A)+t,s}` and
  `β ≥ τ s √m`, `Pr[‖z‖₂ > β] ≤ ρ_s(Λ⊥(A))/ρ_s(Λ⊥(A) + t) · (τ² e^{1-τ²})^{m/2}`.
* `synd_ntruMat_surjective`: the columns of `A = [I | A(h)]` generate `ℤ_q^n`.
-/

open MeasureTheory Real Finset Matrix ZLattice

noncomputable section

namespace Falcon

variable {ι : Type*} [Fintype ι]

/-! ### `ℤ^ι` as a lattice -/

/-- `⌊v⌋` coordinatewise. -/
def zfloor (v : ι → ℝ) : ι → ℤ := fun i => ⌊v i⌋

omit [Fintype ι] in
lemma zfloor_zcast (x : ι → ℤ) : zfloor (zcast x) = x := by
  funext i; simp [zfloor, zcast]

variable (ι) in
/-- `ℤ^ι ⊆ ℝ^ι`. -/
abbrev zLat : Submodule ℤ (ι → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

lemma mem_zLat_iff (v : ι → ℝ) : v ∈ zLat ι ↔ ∃ x : ι → ℤ, zcast x = v := by
  rw [Module.Basis.mem_span_iff_repr_mem]
  constructor
  · intro h
    choose x hx using h
    exact ⟨x, funext fun i => by simpa [zcast] using hx i⟩
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, by simp [zcast]⟩

lemma covolume_zLat : covolume (zLat ι) = 1 := by
  classical
  rw [covolume_eq_det (zLat ι) ((Pi.basisFun ℝ ι).restrictScalars ℤ)]
  have : (Matrix.of ((↑) ∘ ((Pi.basisFun ℝ ι).restrictScalars ℤ)) : Matrix ι ι ℝ) = 1 := by
    ext i j
    simp [Module.Basis.restrictScalars_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [this, det_one, abs_one]

/-- `∑_{x ∈ ℤ^ι} φ(x) = ∑_{v ∈ zLat ι} φ(v)`. -/
lemma tsum_zLat (φ : (ι → ℝ) → ℝ) : ∑' x : ι → ℤ, φ (zcast x) = ∑' v : zLat ι, φ v := by
  let e : (ι → ℤ) ≃ zLat ι :=
    { toFun := fun x => ⟨zcast x, (mem_zLat_iff _).2 ⟨x, rfl⟩⟩
      invFun := fun v => zfloor v
      left_inv := fun x => zfloor_zcast x
      right_inv := fun v => by
        obtain ⟨x, hx⟩ := (mem_zLat_iff _).1 v.2
        apply Subtype.ext
        simp only
        rw [← hx, zfloor_zcast] }
  exact e.tsum_eq (fun v : zLat ι => φ v)

/-- The dual of `ℤ^ι` is `ℤ^ι`. -/
lemma mem_dualLat_zLat_iff (w : ι → ℝ) : w ∈ dualLat (zLat ι) ↔ ∃ m : ι → ℤ, zcast m = w := by
  classical
  constructor
  · intro hw
    have : ∀ i, ∃ k : ℤ, w i = k := by
      intro i
      obtain ⟨k, hk⟩ := hw (Pi.single i 1) ((mem_zLat_iff _).2 ⟨Pi.single i 1, by
        funext j; simp [zcast, Pi.single_apply]⟩)
      exact ⟨k, by rw [← hk]; simp [dotProduct, Pi.single_apply]⟩
    choose m hm using this
    exact ⟨m, funext fun i => (hm i).symm⟩
  · rintro ⟨m, rfl⟩ v hv
    obtain ⟨x, rfl⟩ := (mem_zLat_iff _).1 hv
    exact ⟨∑ i, m i * x i, by simp [dotProduct, zcast]⟩

/-- `ρ_{1/(2πs)}((ℤ^ι)* ∖ {0}) = ρ_{1/(2πs)}(ℤ^ι ∖ {0})`. -/
lemma dualMassL_zLat (s : ℝ) : dualMassL (zLat ι) s = dualMass ι s := by
  let e : (ι → ℤ) ≃ dualLat (zLat ι) :=
    { toFun := fun m => ⟨zcast m, (mem_dualLat_zLat_iff _).2 ⟨m, rfl⟩⟩
      invFun := fun w => zfloor w
      left_inv := fun m => zfloor_zcast m
      right_inv := fun w => by
        obtain ⟨m, hm⟩ := (mem_dualLat_zLat_iff _).1 w.2
        apply Subtype.ext
        simp only
        rw [← hm, zfloor_zcast] }
  rw [dualMassL, dualMass, ← e.tsum_eq]
  refine tsum_congr fun m => ?_
  have hz : (zcast m = 0) ↔ m = 0 := by
    constructor
    · intro h
      have := congrArg zfloor h
      rw [zfloor_zcast] at this
      rw [this]; funext i; simp [zfloor]
    · rintro rfl; funext i; simp [zcast]
  by_cases hm : m = 0
  · subst hm
    have h0 : zcast (0 : ι → ℤ) = 0 := hz.2 rfl
    simp [e, h0]
  · simp only [e, Equiv.coe_fn_mk, hz, hm, ite_false]
    exact rhoR_zcast _ m

/-- The general smoothing parameter of `ℤ^ι` agrees with `smoothingZn`: `η_ε(zLat ι) = η_ε(ℤ^ι)`. -/
theorem smoothingL_zLat (ε : ℝ) : smoothingL (zLat ι) ε = smoothingZn ι ε := by
  simp only [smoothingL, smoothingZn, dualMassL_zLat]

/-! ### The `q`-ary lattice `Λ⊥(A)` -/

variable {n q : ℕ}

lemma synd_add (A : Matrix (Fin n) ι (ZMod q)) (x y : ι → ℤ) :
    synd A (x + y) = synd A x + synd A y := by
  simp only [synd, Pi.add_apply, Int.cast_add]
  rw [← mulVec_add]; rfl

lemma synd_zsmul (A : Matrix (Fin n) ι (ZMod q)) (k : ℤ) (x : ι → ℤ) :
    synd A (k • x) = k • synd A x := by
  simp only [synd, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
  rw [← mulVec_smul]
  congr 1
  funext i; simp

lemma synd_zero (A : Matrix (Fin n) ι (ZMod q)) : synd A 0 = 0 := by
  simp only [synd, Pi.zero_apply, Int.cast_zero]
  exact Matrix.mulVec_zero A

lemma synd_sub (A : Matrix (Fin n) ι (ZMod q)) (x y : ι → ℤ) :
    synd A (x - y) = synd A x - synd A y := by
  simp only [synd, Pi.sub_apply, Int.cast_sub]
  rw [← mulVec_sub]; rfl

/-- `Λ⊥(A) = {x ∈ ℤ^ι : A x ≡ 0 mod q}`, as a submodule of `ℝ^ι`. -/
def qaryLat (A : Matrix (Fin n) ι (ZMod q)) : Submodule ℤ (ι → ℝ) where
  carrier := {v | ∃ x : ι → ℤ, zcast x = v ∧ synd A x = 0}
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x + y, by funext i; simp [zcast], by rw [synd_add, hx, hy, add_zero]⟩
  zero_mem' := ⟨0, by funext i; simp [zcast], synd_zero A⟩
  smul_mem' := by
    rintro k _ ⟨x, rfl, hx⟩
    exact ⟨k • x, by funext i; simp [zcast], by rw [synd_zsmul, hx, smul_zero]⟩

lemma qaryLat_le (A : Matrix (Fin n) ι (ZMod q)) : qaryLat A ≤ zLat ι := by
  rintro _ ⟨x, rfl, _⟩
  exact (mem_zLat_iff _).2 ⟨x, rfl⟩

instance (A : Matrix (Fin n) ι (ZMod q)) : DiscreteTopology (qaryLat A) :=
  DiscreteTopology.of_subset (s := (zLat ι : Set (ι → ℝ)))
    (inferInstanceAs (DiscreteTopology (zLat ι))) (qaryLat_le A)

instance (A : Matrix (Fin n) ι (ZMod q)) [NeZero q] : IsZLattice ℝ (qaryLat A) := by
  classical
  refine ⟨?_⟩
  rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hmem : (q : ℝ) • Pi.basisFun ℝ ι i ∈ (qaryLat A : Set (ι → ℝ)) := by
    refine ⟨(q : ℤ) • Pi.single i 1, ?_, ?_⟩
    · funext j; simp [zcast, Pi.single_apply]
    · rw [synd_zsmul]
      funext j
      simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul]
  have := Submodule.smul_mem (Submodule.span ℝ (qaryLat A : Set (ι → ℝ))) (q : ℝ)⁻¹
    (Submodule.subset_span hmem)
  rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this

/-- The fibre `{x : A x ≡ A t}` is `Λ⊥(A) + t`. -/
def fibreEquiv (A : Matrix (Fin n) ι (ZMod q)) (t : ι → ℤ) :
    {x : ι → ℤ // synd A x = synd A t} ≃ qaryLat A where
  toFun x := ⟨zcast (x.1 - t), x.1 - t, rfl, by rw [synd_sub, x.2, sub_self]⟩
  invFun v := ⟨zfloor v + t, by
    obtain ⟨y, hy, h0⟩ := v.2
    rw [← hy, zfloor_zcast, synd_add, h0, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    simp only [zfloor_zcast, sub_add_cancel]
  right_inv v := by
    apply Subtype.ext
    obtain ⟨y, hy, _⟩ := v.2
    simp only
    rw [← hy, zfloor_zcast, add_sub_cancel_right]

/-- `∑_{x : A x ≡ A t} φ(x) = ∑_{v ∈ Λ⊥(A)} φ(v + t)`. -/
lemma tsum_fibre_qary [DecidableEq (Fin n → ZMod q)] (A : Matrix (Fin n) ι (ZMod q))
    (t : ι → ℤ) (φ : (ι → ℝ) → ℝ) :
    ∑' x : ι → ℤ, (if synd A x = synd A t then φ (zcast x) else 0) =
      ∑' v : qaryLat A, φ ((v : ι → ℝ) + zcast t) := by
  have e1 : ∀ x : ι → ℤ, (if synd A x = synd A t then φ (zcast x) else 0) =
      Set.indicator {x | synd A x = synd A t} (fun x => φ (zcast x)) x := by
    intro x; simp [Set.indicator_apply]
  simp_rw [e1]
  rw [← _root_.tsum_subtype, ← (fibreEquiv A t).tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [fibreEquiv, Equiv.coe_fn_mk]
  congr 1
  funext i; simp [zcast]

/-- The fibre of `x ↦ A x mod q` over `A t` is `Λ⊥(A) + t`:
`fibreMass (synd A) s (synd A t) = ρ_s(Λ⊥(A) + t)`. -/
lemma fibreMass_eq_qary [DecidableEq (Fin n → ZMod q)] (A : Matrix (Fin n) ι (ZMod q)) (s : ℝ)
    (t : ι → ℤ) :
    fibreMass (synd A) s (synd A t) = ∑' v : qaryLat A, rhoR s ((v : ι → ℝ) - -zcast t) := by
  unfold fibreMass
  have := tsum_fibre_qary A t (fun v => rhoR s v)
  simp only [rhoR_zcast] at this
  rw [this]
  exact tsum_congr fun v => by rw [sub_neg_eq_add]

/-- `det(Λ⊥(A)) = q^n` when `x ↦ A x mod q` is surjective. -/
theorem covolume_qaryLat [NeZero q] (A : Matrix (Fin n) ι (ZMod q))
    (hA : Function.Surjective (synd A)) : covolume (qaryLat A) = (q : ℝ) ^ n := by
  have h := covolume_div_covolume_eq_relIndex (qaryLat A) (zLat ι) (qaryLat_le A)
  rw [covolume_zLat, div_one] at h
  rw [h]
  -- the index of `Λ⊥(A)` in `ℤ^ι` is the size of the image of `x ↦ A x mod q`
  set K := (zLat ι).toAddSubgroup
  let φ : K →+ (Fin n → ZMod q) :=
    { toFun := fun v => synd A (zfloor (v : ι → ℝ))
      map_zero' := by
        have : zfloor ((0 : K) : ι → ℝ) = 0 := by funext i; simp [zfloor]
        simp only [this, synd_zero]
      map_add' := fun v w => by
        obtain ⟨x, hx⟩ := (mem_zLat_iff _).1 v.2
        obtain ⟨y, hy⟩ := (mem_zLat_iff _).1 w.2
        have hxy : ((v + w : K) : ι → ℝ) = zcast (x + y) := by
          rw [AddSubgroup.coe_add, ← hx, ← hy]; funext i; simp [zcast]
        rw [hxy, ← hx, ← hy, zfloor_zcast, zfloor_zcast, zfloor_zcast, synd_add] }
  have hker : φ.ker = (qaryLat A).toAddSubgroup.addSubgroupOf K := by
    ext v
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    obtain ⟨x, hx⟩ := (mem_zLat_iff _).1 v.2
    change synd A (zfloor (v : ι → ℝ)) = 0 ↔ (v : ι → ℝ) ∈ qaryLat A
    rw [← hx, zfloor_zcast]
    constructor
    · intro h0; exact ⟨x, rfl, h0⟩
    · rintro ⟨y, hy, h0⟩
      have : y = x := by
        have := congrArg zfloor hy
        rwa [zfloor_zcast, zfloor_zcast] at this
      rwa [← this]
  have hsurj : Function.Surjective φ := by
    intro u
    obtain ⟨x, rfl⟩ := hA u
    refine ⟨⟨zcast x, (mem_zLat_iff _).2 ⟨x, rfl⟩⟩, ?_⟩
    change synd A (zfloor (zcast x)) = synd A x
    rw [zfloor_zcast]
  rw [AddSubgroup.relIndex, ← hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  rw [AddSubgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  push_cast
  rfl

/-- Lemma 2 for the coset `Λ⊥(A) + t` of a `q`-ary lattice: for `z ← D_{Λ⊥(A)+t,s}` and
`β ≥ τ s √m`, `Pr[‖z‖₂ > β] ≤ ρ_s(Λ⊥(A))/ρ_s(Λ⊥(A) + t) · (τ² e^{1-τ²})^{m/2}`, where
`ρ_s(Λ⊥(A) + t) = fibreMass (synd A) s (synd A t)` (`fibreMass_eq_qary`). -/
theorem tail_qary_lemma2 [NeZero q] [DecidableEq (Fin n → ZMod q)] (A : Matrix (Fin n) ι (ZMod q))
    {s τ β : ℝ} (hs : 0 < s)
    (hτ : 1 ≤ τ) (hβ : τ * s * √(Fintype.card ι) ≤ β)
    (t : ι → ℤ) :
    (∑' x : ι → ℤ, (if synd A x = synd A t then
        (if β ^ 2 < sqNorm (zcast x) then rho s x else 0) else 0)) /
        fibreMass (synd A) s (synd A t) ≤
      (∑' v : qaryLat A, rhoR s (v : ι → ℝ)) / fibreMass (synd A) s (synd A t) *
        (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ Fintype.card ι := by
  set Λ := qaryLat A
  set N := Fintype.card ι
  set X := (√(exp (1 - τ ^ 2) * τ ^ 2)) ^ N
  have hX : 0 ≤ X := by positivity
  have e := tsum_fibre_qary A t (fun w => if β ^ 2 < sqNorm w then rhoR s w else 0)
  simp only [rhoR_zcast] at e
  rw [e, fibreMass_eq_qary]
  simp only [sub_neg_eq_add]
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hsum2 : Summable fun v : Λ => (if τ * s * √N < √(sqNorm ((v : ι → ℝ) + zcast t)) then
      rhoR s ((v : ι → ℝ) + zcast t) else 0) := by
    refine (summable_lattice Λ hs (-zcast t)).of_nonneg_of_le (fun v => by
      split_ifs <;> simp [(rhoR_pos _ _).le]) (fun v => ?_)
    rw [sub_neg_eq_add]
    split_ifs <;> simp [(rhoR_pos _ _).le]
  have hle : ∑' v : Λ, (if β ^ 2 < sqNorm ((v : ι → ℝ) + zcast t) then
        rhoR s ((v : ι → ℝ) + zcast t) else 0) ≤
      ∑' v : Λ, (if τ * s * √N < √(sqNorm ((v : ι → ℝ) + zcast t)) then
        rhoR s ((v : ι → ℝ) + zcast t) else 0) := by
    refine Summable.tsum_le_tsum (fun v => ?_) (hsum2.of_nonneg_of_le (fun v => by
      split_ifs <;> simp [(rhoR_pos _ _).le]) (fun v => ?_)) hsum2
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hβ.trans_lt ((Real.lt_sqrt hβ0).2 h1)) h2
      · exact (rhoR_pos _ _).le
      · rfl
    · split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hβ.trans_lt ((Real.lt_sqrt hβ0).2 h1)) h2
      · exact (rhoR_pos _ _).le
      · rfl
  exact (div_le_div_of_nonneg_right hle (tsum_nonneg fun _ => (rhoR_pos _ _).le)).trans
    (lemma2 Λ hs hτ (zcast t))

section NTRU

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

lemma synd_ntruMat_surjective (h : Rq n q) : Function.Surjective (synd (ntruMat n q h)) := by
  intro c
  refine ⟨Sum.elim (fun i => ((c i).val : ℤ)) 0, ?_⟩
  simp only [synd, ntruMat, ZMod.natCast_val, Matrix.fromCols_mulVec, Function.comp_def,
    Sum.elim_inl, ZMod.intCast_cast, ZMod.cast_id', id_eq, Matrix.one_mulVec, Sum.elim_inr,
    Pi.zero_apply, Int.cast_zero, add_eq_left]
  exact Matrix.mulVec_zero _

end NTRU

end Falcon
