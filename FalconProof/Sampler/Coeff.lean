import FalconProof.Sampler.Tower
import FalconProof.Lattice.NTRU

/-!
# The tower is the paper's `Q(k) = ℝ[X]/(X^{2^k} + 1)` (and `R(k) = ℤ[X]/(X^{2^k} + 1)`)

For a commutative ring `K`, a `KTower K` is a family of rings `C k` with `C 0 ≅ K` (`X ↦ -1`)
and `C (k+1) ≅ C(k)[X]/(X² - ξ_k)` (`X ↦ ξ_{k+1}`). Both `Qd` (over `ℝ`, `QTower`) and `Rd`
(over `ℤ`, `ZTower`) are such towers.

* `towEquiv T k : C k ≃+* K[X]/(X^{2^k} + 1)` sends `p₀ + ξ p₁` (with `ξ² = ξ_k`) to
  `p₀(X²) + X p₁(X²)`, as in the definition of `V_{2^{k+1}/2^k}`.
* `coefEquiv T k : C k ≃ (Fin (2^k) → K)` is the coefficient vector (natural order
  `1, X, …, X^{2^k - 1}`): the coefficient `2i + b` of `a` is the coefficient `i` of `p_b`.
  `towEquiv_coeff`: it is the coordinate vector of `towEquiv T k a` in `coeffBasis`.
* `Qd.coefR`, `Rd.coefZ`: the coefficient vectors over `ℝ` and `ℤ`; `coefR_cast`: they agree on
  `R(k) ⊂ Q(k)`.
* `Qd.ip_eq_coef`: `⟨a, b⟩ = Σ_j a_j b_j`, the paper's `⟨·,·⟩₂` (the coefficient `ℓ₂` inner
  product), which the paper uses for Gram–Schmidt and for the isometry `⟨V(a), V(b)⟩₂ = ⟨a, b⟩₂`;
  for it, `ρ_s(B(t - z))` in Lemma 22 is the Gaussian of `ℤ^{2n}`. The sum over the `n/2` roots
  `ζ` that the paper defines first is not used afterwards.
-/

open Polynomial Finset

noncomputable section

namespace Falcon

instance (k : ℕ) : NeZero (2 ^ k) := ⟨pow_ne_zero k two_ne_zero⟩

instance : Unique (Fin (2 ^ 0)) := inferInstanceAs (Unique (Fin 1))

lemma val_default_pow_zero : ((default : Fin (2 ^ 0)) : ℕ) = 0 := rfl

section Generic

variable (K : Type) [CommRing K] [Nontrivial K]

/-- The paper's `K[X]/(X^{2^k} + 1)`. -/
abbrev PolyQ (k : ℕ) : Type := AdjoinRoot (ntruPoly (2 ^ k) K)

variable {K}

lemma coeffBasis_eq_pow (n : ℕ) [NeZero n] (j : Fin n) :
    coeffBasis n K j = AdjoinRoot.root (ntruPoly n K) ^ (j : ℕ) := by
  simp only [coeffBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

lemma root_pow_self (n : ℕ) : AdjoinRoot.root (ntruPoly n K) ^ n = -1 := by
  have h := AdjoinRoot.eval₂_root (ntruPoly n K)
  simp only [ntruPoly, eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

variable (K)

/-- `K[X]/(X^{2^k}+1) → K[X]/(X^{2^{k+1}}+1)`, `X ↦ X²` (the inclusion of `Q(k)` in `Q(k+1)`). -/
def squareHom (k : ℕ) : PolyQ K k →ₐ[K] PolyQ K (k + 1) :=
  AdjoinRoot.liftAlgHom (ntruPoly (2 ^ k) K) (Algebra.ofId K _)
    (AdjoinRoot.root (ntruPoly (2 ^ (k + 1)) K) ^ 2) (by
      simp only [ntruPoly, eval₂_add, eval₂_X_pow, map_one, eval₂_one, ← pow_mul]
      rw [mul_comm, ← pow_succ, root_pow_self, neg_add_cancel])

lemma squareHom_root (k : ℕ) :
    squareHom K k (AdjoinRoot.root _) = AdjoinRoot.root (ntruPoly (2 ^ (k + 1)) K) ^ 2 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- A tower of rings over `K`: `C 0 ≅ K` with `ξ_0 ↦ -1`, and
`C (k+1) ≅ C(k)[X]/(X² - ξ_k)` with `ξ_{k+1} ↦ X`. -/
structure KTower where
  C : ℕ → Type
  [inst : ∀ k, CommRing (C k)]
  ξ : ∀ k, C k
  base : C 0 ≃+* K
  base_ξ : base (ξ 0) = -1
  step : ∀ k, C (k + 1) ≃+* QuadraticAlgebra (C k) (ξ k) 0
  step_ξ : ∀ k, step k (ξ (k + 1)) = ⟨0, 1⟩

attribute [instance] KTower.inst

variable {K} (T : KTower K)

/-- `p₀ + ξ p₁ ↦ ι(φ p₀) + X ι(φ p₁)` with `ι(X) = X²`. -/
def qaHom {k : ℕ} (φ : T.C k →+* PolyQ K k) (hφ : φ (T.ξ k) = AdjoinRoot.root _) :
    QuadraticAlgebra (T.C k) (T.ξ k) 0 →+* PolyQ K (k + 1) where
  toFun x := squareHom K k (φ x.re) + AdjoinRoot.root _ * squareHom K k (φ x.im)
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    have hr : squareHom K k (φ (T.ξ k)) = AdjoinRoot.root (ntruPoly (2 ^ (k + 1)) K) ^ 2 := by
      rw [hφ, squareHom_root]
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, zero_mul,
      add_zero, hr]
    ring
  map_zero' := by simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring

/-- The ring map `C k → K[X]/(X^{2^k}+1)`, with `ξ_k ↦ X`. -/
def towHomP : (k : ℕ) → {φ : T.C k →+* PolyQ K k // φ (T.ξ k) = AdjoinRoot.root _}
  | 0 => ⟨(algebraMap K (PolyQ K 0)).comp T.base.toRingHom, by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, T.base_ξ,
        map_neg, map_one, ← root_pow_self (2 ^ 0)]
      exact pow_one _⟩
  | k + 1 => ⟨(qaHom T (towHomP k).1 (towHomP k).2).comp (T.step k).toRingHom, by
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, T.step_ξ]
      simp [qaHom]⟩

/-- The index `2i + b` of `Fin (2^(k+1))` for `i ∈ Fin (2^k)`, `b ∈ Fin 2`. -/
def pe (k : ℕ) : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 2 k).symm)

lemma pe_val (k : ℕ) (i : Fin (2 ^ k)) (b : Fin 2) : ((pe k (i, b) : Fin (2 ^ (k + 1))) : ℕ) =
    b + 2 * i := rfl

/-- `V_{2^{k+1}/2^k}` on coefficient vectors: `(v₀, v₁) ↦ w` with `w_{2i+b} = (v_b)_i`. -/
def interleave (k : ℕ) : (Fin (2 ^ k) → K) × (Fin (2 ^ k) → K) ≃ (Fin (2 ^ (k + 1)) → K) where
  toFun v j := ![v.1, v.2] ((pe k).symm j).2 ((pe k).symm j).1
  invFun w := (fun i => w (pe k (i, 0)), fun i => w (pe k (i, 1)))
  left_inv v := by
    ext i <;> simp
  right_inv w := by
    have h : ∀ p : Fin (2 ^ k) × Fin 2,
        ![fun i => w (pe k (i, 0)), fun i => w (pe k (i, 1))] p.2 p.1 = w (pe k p) := by
      rintro ⟨i, b⟩; fin_cases b <;> rfl
    funext j
    simp only
    rw [h, Equiv.apply_symm_apply]

lemma interleave_apply (k : ℕ) (v : (Fin (2 ^ k) → K) × (Fin (2 ^ k) → K)) (i : Fin (2 ^ k))
    (b : Fin 2) : interleave k v (pe k (i, b)) = ![v.1, v.2] b i := by
  simp [interleave]

/-- The coefficient vector `C k ≃ K^{2^k}` in the order `1, X, …, X^{2^k - 1}`. -/
def coefEquiv : (k : ℕ) → T.C k ≃ (Fin (2 ^ k) → K)
  | 0 => T.base.toEquiv.trans (Equiv.funUnique (Fin (2 ^ 0)) K).symm
  | k + 1 => ((T.step k).toEquiv.trans (QuadraticAlgebra.equivProd _ _)).trans
      (((coefEquiv k).prodCongr (coefEquiv k)).trans (interleave k))

lemma coefEquiv_zero (x : T.C 0) (j : Fin (2 ^ 0)) : coefEquiv T 0 x j = T.base x := rfl

lemma coefEquiv_succ (k : ℕ) (x : T.C (k + 1)) (i : Fin (2 ^ k)) (b : Fin 2) :
    coefEquiv T (k + 1) x (pe k (i, b)) =
      coefEquiv T k (![(T.step k x).re, (T.step k x).im] b) i := by
  rw [coefEquiv, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, interleave_apply]
  fin_cases b <;> rfl

/-- Sums over `Fin (2^(k+1))` split into the even and odd coefficients. -/
lemma sum_fin_pow_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (g : Fin (2 ^ (k + 1)) → M) :
    ∑ j, g j = ∑ i : Fin (2 ^ k), ∑ b : Fin 2, g (pe k (i, b)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (pe k) _ _ fun _ => rfl).symm

/-- `towHom a = Σ_j a_j X^j` for the coefficient vector `a_j` of `a`. -/
theorem towHom_eq (k : ℕ) (x : T.C k) :
    (towHomP T k).1 x = (coeffBasis (2 ^ k) K).equivFun.symm (coefEquiv T k x) := by
  rw [Module.Basis.equivFun_symm_apply]
  induction k with
  | zero =>
    rw [Fintype.sum_unique, coeffBasis_eq_pow, coefEquiv_zero, val_default_pow_zero,
      show AdjoinRoot.root (ntruPoly (2 ^ 0) K) ^ 0 = 1 from pow_zero _]
    rw [Algebra.smul_def, mul_one]
    rfl
  | succ k ih =>
    rw [sum_fin_pow_succ]
    simp only [coeffBasis_eq_pow, pe_val, coefEquiv_succ, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change qaHom T (towHomP T k).1 (towHomP T k).2 (T.step k x) = _
    simp only [qaHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ih, coeffBasis_eq_pow,
      map_sum, map_smul, map_pow, squareHom_root, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_zero, Fin.val_one, zero_add, mul_smul_comm, ← pow_mul, ← pow_succ']
    rw [add_comm 1]

lemma towHom_bijective (k : ℕ) : Function.Bijective (towHomP T k).1 := by
  have : ⇑(towHomP T k).1 =
      (coeffBasis (2 ^ k) K).equivFun.symm ∘ coefEquiv T k := funext (towHom_eq T k)
  rw [this]
  exact (coeffBasis (2 ^ k) K).equivFun.symm.bijective.comp (coefEquiv T k).bijective

/-- **The isomorphism of the tower with `K[X]/(X^{2^k}+1)`.** -/
def towEquiv (k : ℕ) : T.C k ≃+* PolyQ K k :=
  RingEquiv.ofBijective (towHomP T k).1 (towHom_bijective T k)

lemma towEquiv_gen (k : ℕ) : towEquiv T k (T.ξ k) = AdjoinRoot.root _ := (towHomP T k).2

/-- `towEquiv` on `C(k+1) ≅ C(k)[X]/(X² - ξ_k)`: `p₀ + ξ p₁ ↦ p₀(X²) + X p₁(X²)`. -/
lemma towEquiv_succ (k : ℕ) (x : T.C (k + 1)) :
    towEquiv T (k + 1) x = squareHom K k (towEquiv T k (T.step k x).re) +
      AdjoinRoot.root _ * squareHom K k (towEquiv T k (T.step k x).im) := rfl

/-- The coefficients of `towEquiv a` in `1, X, …, X^{2^k-1}` are the coefficient vector of `a`. -/
theorem towEquiv_coeff (k : ℕ) (x : T.C k) :
    (coeffBasis (2 ^ k) K).equivFun (towEquiv T k x) = coefEquiv T k x := by
  rw [show towEquiv T k x = (towHomP T k).1 x from rfl, towHom_eq, LinearEquiv.apply_symm_apply]

end Generic

/-! ### The two towers -/

/-- `Q(k)` as a tower over `ℝ`. -/
def QTower : KTower ℝ where
  C := Qd
  ξ := Qd.gen
  base := RingEquiv.refl ℝ
  base_ξ := rfl
  step k := RingEquiv.refl (Qd (k + 1))
  step_ξ _ := rfl

/-- `R(k)` as a tower over `ℤ`. -/
def ZTower : KTower ℤ where
  C := Rd
  ξ := Rd.gen
  base := RingEquiv.refl ℤ
  base_ξ := rfl
  step k := RingEquiv.refl (Rd (k + 1))
  step_ξ _ := rfl

/-- The coefficient vector of `a ∈ Q(k)`. -/
def Qd.coefR (k : ℕ) : Qd k ≃ (Fin (2 ^ k) → ℝ) := coefEquiv QTower k

/-- The coefficient vector of `a ∈ R(k)`. -/
def Rd.coefZ (k : ℕ) : Rd k ≃ (Fin (2 ^ k) → ℤ) := coefEquiv ZTower k

/-- The isomorphism `Q(k) ≃ ℝ[X]/(X^{2^k}+1)`. -/
def Qd.toPoly (k : ℕ) : Qd k ≃+* PolyQ ℝ k := towEquiv QTower k

/-- The isomorphism `R(k) ≃ ℤ[X]/(X^{2^k}+1)`. -/
def Rd.toPoly (k : ℕ) : Rd k ≃+* PolyQ ℤ k := towEquiv ZTower k

lemma Qd.coefR_succ (k : ℕ) (x : Qd (k + 1)) (i : Fin (2 ^ k)) (b : Fin 2) :
    Qd.coefR (k + 1) x (pe k (i, b)) =
      Qd.coefR k (![x.re, x.im] b) i :=
  coefEquiv_succ QTower k x i b

lemma Rd.coefZ_succ (k : ℕ) (x : Rd (k + 1)) (i : Fin (2 ^ k)) (b : Fin 2) :
    Rd.coefZ (k + 1) x (pe k (i, b)) =
      Rd.coefZ k (![(Rd.toV x).1, (Rd.toV x).2] b) i :=
  coefEquiv_succ ZTower k x i b

/-- The coefficients of `a ∈ R(k)` in `Q(k)` are its integer coefficients. -/
theorem Qd.coefR_cast : ∀ (k : ℕ) (z : Rd k) (j : Fin (2 ^ k)),
    Qd.coefR k (Rd.cast k z) j = (Rd.coefZ k z j : ℝ)
  | 0, z, j => rfl
  | k + 1, z, j => by
    obtain ⟨⟨i, b⟩, rfl⟩ := (pe k).surjective j
    rw [Qd.coefR_succ, Rd.coefZ_succ]
    fin_cases b <;> exact Qd.coefR_cast k _ i

/-- **The coefficient inner product**: `⟨a, b⟩ = ct(a b†) = Σ_j a_j b_j`. -/
theorem Qd.ip_eq_coef : ∀ (k : ℕ) (a b : Qd k),
    Qd.ip a b = ∑ j, Qd.coefR k a j * Qd.coefR k b j
  | 0, a, b => by rw [Fintype.sum_unique]; rfl
  | k + 1, a, b => by
    rw [Qd.ip_succ, sum_fin_pow_succ]
    simp only [Qd.coefR_succ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_add_distrib, Qd.ip_eq_coef k]

/-- `‖x‖₂²` for `x ∈ Q(k)^ι` is the sum of the squares of all coefficients. -/
theorem Qd.nrm_eq_coef {ι : Type*} [Fintype ι] (k : ℕ) (x : ι → Qd k) :
    Qd.nrm x = ∑ r, ∑ j, Qd.coefR k (x r) j ^ 2 := by
  simp only [Qd.nrm, Qd.ip_eq_coef, sq]

/-- **`fftV` is the paper's `V_{2^{k+1}/2^k}`**: for `(p₀, p₁) = V(a)`,
`a(X) = p₀(X²) + X p₁(X²)` in `ℝ[X]/(X^{2^{k+1}}+1)`. -/
theorem fftV_spec (k : ℕ) (a : Qd (k + 1)) :
    Qd.toPoly (k + 1) a = squareHom ℝ k (Qd.toPoly k (fftV a).1) +
      AdjoinRoot.root _ * squareHom ℝ k (Qd.toPoly k (fftV a).2) := rfl

/-- The pair `(p₀, p₁)` with `a(X) = p₀(X²) + X p₁(X²)` is unique, so it is `V(a)`. -/
theorem fftV_unique (k : ℕ) (a : Qd (k + 1)) (p : Qd k × Qd k)
    (h : Qd.toPoly (k + 1) a = squareHom ℝ k (Qd.toPoly k p.1) +
      AdjoinRoot.root _ * squareHom ℝ k (Qd.toPoly k p.2)) : p = fftV a := by
  have e : a = Qd.mk p.1 p.2 := (Qd.toPoly (k + 1)).injective (by rw [h]; rfl)
  rw [e]; rfl

/-- `Rd.toV` is `V_{2^{k+1}/2^k}` on `ℤ[X]/(X^{2^{k+1}}+1)`. -/
theorem toV_spec (k : ℕ) (a : Rd (k + 1)) :
    Rd.toPoly (k + 1) a = squareHom ℤ k (Rd.toPoly k (Rd.toV a).1) +
      AdjoinRoot.root _ * squareHom ℤ k (Rd.toPoly k (Rd.toV a).2) := rfl

end Falcon
