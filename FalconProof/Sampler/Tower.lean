import Mathlib.Algebra.QuadraticAlgebra.Defs
import FalconProof.Sampler.GaussZ

/-!
# The tower of rings of the FFO sampler (Section F.3)

`Qd k` is the level `Q(k)` of the tower `ℝ = Q(0) ⊂ Q(1) ⊂ ⋯`, of dimension `2^k` over `ℝ`, built
as `Q(k+1) = Q(k)[X]/(X² - ξ_k)` where `ξ_k` is the image of `X` in `Q(k)` (and `ξ_0 = -1`). An
element of `Q(k+1)` is a pair `(p₀, p₁)` standing for `p₀(X²) + X p₁(X²)`, so
`Q(k) ≅ ℝ[X]/(X^{2^k} + 1)`. On each level:

* `Qd.adj` is the adjoint `a ↦ a†` (`a†(ζ) = conj(a(ζ))`): `(p₀ + X p₁)† = p₀† + X ξ† p₁†`, since
  `X† = X⁻¹ = X ξ⁻¹` and `ξ† = ξ⁻¹`;
* `Qd.ct` is the constant coefficient, and `Qd.ip a b = ct(a b†)` is the inner product of the
  coefficient vectors of `a` and `b`; `Qd.nrm x = Σ_r ip(x_r, x_r)` is the squared ℓ₂ norm of
  the coefficient vector of `x ∈ Q(k)^ι`;
* `Rd k ⊂ Q(k)` is the ring of integers `ℤ[X]/(X^{2^k} + 1)`, built by the same recursion
  (`zlevel`), with the ring embedding `Rd.cast`.

The operators of the paper (one level, `d = k + 1`):
* `fftV a = (p₀, p₁)`, the map `V_{2^d/2^{d-1}}` (on `Rd`: `Rd.toV`, with inverse `Rd.ofV`);
* `fftM a = [[p₀, ξ p₁], [p₁, p₀]] = [V(a) V(Xa)]`, the map `M_{2^d/2^{d-1}}`; `Mcol b` applies it
  to a column vector `b ∈ Q(d)^ι` and gives the two columns of `M(b) ∈ Q(d-1)^{(ι×2) × 2}`.

The properties cited from [DP16] that the proof of Lemma 22 uses hold here with short proofs:
`bmul_Mcol` (`V(xb) = M(b)V(x)`, coordinatewise for `b ∈ Q(k+1)^ι`), `gram_Mcol`
(`M(b†b) = M(b)†M(b)`, from `M(AB) = M(A)M(B)` and `M(a†) = M(a)†`), and `nrm_Vvec` (`V` is an
isometry for the coefficient ℓ₂ norm).

For a two-column basis `B = (b₀, b₁) ∈ Q(k)^{ι×2}`: `gram B = B†B`, the `LDL†` decomposition of a
self-adjoint `2 × 2` matrix (`ldlL`, `ldlD1`; `D₀₀ = Q₀₀`), and the Gram–Schmidt vector
`b̃₁ = b₁ - L₀₁ b₀` (`gs1`, with `b̃₀ = b₀`).
-/

open Finset

noncomputable section

namespace Falcon

/-! ### The levels of the tower -/

/-- One level of the tower: a commutative ring `C`, the image `ξ` of `X` in `C`, the adjoint and the
constant coefficient. -/
structure TowerLevel where
  C : Type
  ring : CommRing C
  ξ : C
  adj : C →+* C
  ct : C →+ ℝ
  adj_adj : ∀ x, adj (adj x) = x
  ξ_adj : ξ * adj ξ = 1

attribute [instance] TowerLevel.ring

/-- `Q(k+1) = Q(k)[X]/(X² - ξ_k)`, with `ξ_{k+1} = X`, `(p₀ + X p₁)† = p₀† + X ξ_k† p₁†` and
`ct(p₀ + X p₁) = ct(p₀)`. -/
def TowerLevel.succ (P : TowerLevel) : TowerLevel where
  C := QuadraticAlgebra P.C P.ξ 0
  ring := inferInstance
  ξ := ⟨0, 1⟩
  adj :=
    { toFun := fun x => ⟨P.adj x.re, P.adj P.ξ * P.adj x.im⟩
      map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y => by
        have h := P.ξ_adj
        ext <;> simp
        · linear_combination (-(P.adj x.im * P.adj y.im * P.adj P.ξ)) * h
        · ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp; ring }
  ct := (P.ct).comp (QuadraticAlgebra.reₗ (R := P.C) (a := P.ξ) (b := 0)).toAddMonoidHom
  adj_adj := fun x => by
    have h := P.ξ_adj
    ext
    · simp [P.adj_adj]
    · simp [P.adj_adj]; linear_combination x.im * h
  ξ_adj := by
    have h := P.ξ_adj
    ext <;> simp [h, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The levels `Q(0) = ℝ` (with `ξ_0 = -1`, trivial adjoint) and `Q(k+1) = Q(k)[X]/(X² - ξ_k)`. -/
def level : ℕ → TowerLevel
  | 0 => { C := ℝ, ring := inferInstance, ξ := -1, adj := RingHom.id ℝ, ct := AddMonoidHom.id ℝ,
           adj_adj := fun _ => rfl, ξ_adj := by norm_num }
  | k + 1 => (level k).succ

/-- The level `Q(k) ≅ ℝ[X]/(X^{2^k} + 1)` of the tower. -/
abbrev Qd (k : ℕ) : Type := (level k).C

namespace Qd

variable {k : ℕ}

/-- The image `ξ_k` of `X` of `Q(k)`; `X² = ξ_k` in `Q(k+1)`. -/
def gen (k : ℕ) : Qd k := (level k).ξ

/-- The adjoint `a ↦ a†`. -/
def adj : Qd k →+* Qd k := (level k).adj

/-- The constant coefficient. -/
def ct : Qd k →+ ℝ := (level k).ct

lemma adj_adj (x : Qd k) : adj (adj x) = x := (level k).adj_adj x

lemma gen_mul_adj (k : ℕ) : gen k * adj (gen k) = 1 := (level k).ξ_adj

/-- The first component `p₀` of `a = p₀(X²) + X p₁(X²)`. -/
def re (x : Qd (k + 1)) : Qd k := QuadraticAlgebra.re (a := gen k) (b := 0) x

/-- The second component `p₁` of `a = p₀(X²) + X p₁(X²)`. -/
def im (x : Qd (k + 1)) : Qd k := QuadraticAlgebra.im (a := gen k) (b := 0) x

/-- `p₀(X²) + X p₁(X²)`. -/
def mk (a b : Qd k) : Qd (k + 1) := (⟨a, b⟩ : QuadraticAlgebra (Qd k) (gen k) 0)

@[simp] lemma re_mk (a b : Qd k) : (mk a b).re = a := rfl
@[simp] lemma im_mk (a b : Qd k) : (mk a b).im = b := rfl

lemma ext {x y : Qd (k + 1)} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y :=
  QuadraticAlgebra.ext h1 h2

@[simp] lemma re_add (x y : Qd (k + 1)) : (x + y).re = x.re + y.re := rfl
@[simp] lemma im_add (x y : Qd (k + 1)) : (x + y).im = x.im + y.im := rfl
@[simp] lemma re_sub (x y : Qd (k + 1)) : (x - y).re = x.re - y.re := rfl
@[simp] lemma im_sub (x y : Qd (k + 1)) : (x - y).im = x.im - y.im := rfl
@[simp] lemma re_neg (x : Qd (k + 1)) : (-x).re = -x.re := rfl
@[simp] lemma im_neg (x : Qd (k + 1)) : (-x).im = -x.im := rfl
@[simp] lemma re_zero : (0 : Qd (k + 1)).re = 0 := rfl
@[simp] lemma im_zero : (0 : Qd (k + 1)).im = 0 := rfl

@[simp] lemma re_mul (x y : Qd (k + 1)) : (x * y).re = x.re * y.re + gen k * x.im * y.im := rfl

@[simp] lemma im_mul (x y : Qd (k + 1)) : (x * y).im = x.re * y.im + x.im * y.re := by
  change x.re * y.im + x.im * y.re + 0 * x.im * y.im = _
  ring

@[simp] lemma re_gen : (gen (k + 1)).re = 0 := rfl
@[simp] lemma im_gen : (gen (k + 1)).im = 1 := rfl

@[simp] lemma re_adj (x : Qd (k + 1)) : (adj x).re = adj x.re := rfl
@[simp] lemma im_adj (x : Qd (k + 1)) : (adj x).im = adj (gen k) * adj x.im := rfl

lemma ct_succ (x : Qd (k + 1)) : ct x = ct x.re := rfl

/-- `Q(0) = ℝ`. -/
def toR : Qd 0 →+* ℝ := RingHom.id ℝ

lemma toR_adj (x : Qd 0) : toR (adj x) = toR x := rfl


/-- `re` as an additive map, for sums. -/
def reHom : Qd (k + 1) →+ Qd k where
  toFun := re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `im` as an additive map, for sums. -/
def imHom : Qd (k + 1) →+ Qd k where
  toFun := im
  map_zero' := rfl
  map_add' _ _ := rfl

lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → Qd (k + 1)) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := map_sum reHom f s

lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → Qd (k + 1)) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := map_sum imHom f s

/-! ### The coefficient inner product -/

/-- `⟨a, b⟩ = ct(a b†)`, the inner product of the coefficient vectors of `a` and `b`. -/
def ip (a b : Qd k) : ℝ := ct (a * adj b)

/-- `V` is an isometry: `⟨a, b⟩ = ⟨a₀, b₀⟩ + ⟨a₁, b₁⟩` for `a = a₀(X²) + X a₁(X²)`. -/
lemma ip_succ (a b : Qd (k + 1)) : ip a b = ip a.re b.re + ip a.im b.im := by
  have h := gen_mul_adj k
  unfold ip
  rw [ct_succ, re_mul, re_adj, im_adj, ← map_add]
  congr 1
  linear_combination (a.im * adj b.im) * h

lemma ip_zero_level (a b : Qd 0) : ip a b = toR a * toR b := rfl

variable {ι : Type*} [Fintype ι]

/-- `‖x‖₂²` for the coefficient vector of `x ∈ Q(k)^ι`. -/
def nrm (x : ι → Qd k) : ℝ := ∑ r, ip (x r) (x r)

/-- **Pythagoras**: if `Σ_r u_r v_r† = 0`, then `‖u + v‖₂² = ‖u‖₂² + ‖v‖₂²`. -/
lemma nrm_add_orth (u v : ι → Qd k) (h : ∑ r, u r * adj (v r) = 0) :
    nrm (u + v) = nrm u + nrm v := by
  have h' : ∑ r, v r * adj (u r) = 0 := by
    have := congrArg adj h
    rw [map_sum, map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, adj_adj, mul_comm]
  have hct : ∑ r, ct (u r * adj (v r)) = 0 := by rw [← map_sum, h, map_zero]
  have hct' : ∑ r, ct (v r * adj (u r)) = 0 := by rw [← map_sum, h', map_zero]
  unfold nrm ip
  simp only [Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib, hct, hct']
  ring

end Qd

/-! ### The integers `R(k)` -/

/-- One level `R(k)` of the integer tower, a subring of the level `P = Q(k)`: the ring, the image
`ξ` of `X`, and the embedding into `Q(k)`. -/
structure ZLevel (P : TowerLevel) where
  C : Type
  ring : CommRing C
  ξ : C
  cast : C →+* P.C
  cast_ξ : cast ξ = P.ξ

attribute [instance] ZLevel.ring

/-- `R(k+1) = R(k)[X]/(X² - ξ_k)` inside `Q(k+1)`. -/
def ZLevel.succ {P : TowerLevel} (Z : ZLevel P) : ZLevel P.succ where
  C := QuadraticAlgebra Z.C Z.ξ 0
  ring := inferInstance
  ξ := ⟨0, 1⟩
  cast :=
    { toFun := fun x => ⟨Z.cast x.re, Z.cast x.im⟩
      map_one' := by
        change (⟨Z.cast 1, Z.cast 0⟩ : QuadraticAlgebra P.C P.ξ 0) = 1
        ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
      map_mul' := fun x y => by
        change (⟨Z.cast (x * y).re, Z.cast (x * y).im⟩ : QuadraticAlgebra P.C P.ξ 0) =
          (⟨Z.cast x.re, Z.cast x.im⟩ : QuadraticAlgebra P.C P.ξ 0) * ⟨Z.cast y.re, Z.cast y.im⟩
        ext <;> simp [Z.cast_ξ]
      map_zero' := by
        change (⟨Z.cast 0, Z.cast 0⟩ : QuadraticAlgebra P.C P.ξ 0) = 0
        ext <;> simp
      map_add' := fun x y => by
        change (⟨Z.cast (x + y).re, Z.cast (x + y).im⟩ : QuadraticAlgebra P.C P.ξ 0) =
          (⟨Z.cast x.re, Z.cast x.im⟩ : QuadraticAlgebra P.C P.ξ 0) + ⟨Z.cast y.re, Z.cast y.im⟩
        ext <;> simp }
  cast_ξ := by
    change (⟨Z.cast 0, Z.cast 1⟩ : QuadraticAlgebra P.C P.ξ 0) = ⟨0, 1⟩
    ext <;> simp

/-- The levels `R(0) = ℤ ⊂ Q(0)` and `R(k+1) = R(k)[X]/(X² - ξ_k) ⊂ Q(k+1)`. -/
def zlevel : (k : ℕ) → ZLevel (level k)
  | 0 => { C := ℤ, ring := inferInstance, ξ := -1, cast := Int.castRingHom ℝ,
           cast_ξ := by change (Int.castRingHom ℝ) (-1) = (-1 : ℝ); simp }
  | k + 1 => (zlevel k).succ

/-- `R(k) = ℤ[X]/(X^{2^k} + 1)`, as `p₀(X²) + X p₁(X²)` with `p₀, p₁ ∈ R(k-1)`. -/
abbrev Rd (k : ℕ) : Type := (zlevel k).C

/-- The embedding `R(k) ⊂ Q(k)`. -/
def Rd.cast (k : ℕ) : Rd k →+* Qd k := (zlevel k).cast

/-- The image `ξ_k` of `X` of `R(k)`. -/
def Rd.gen (k : ℕ) : Rd k := (zlevel k).ξ

/-- `R(0) = ℤ`. -/
def Rd.toZ (z : Rd 0) : ℤ := z

/-- `ℤ = R(0)`. -/
def Rd.ofZ (z : ℤ) : Rd 0 := z

lemma Rd.toR_cast (z : Rd 0) : Qd.toR (Rd.cast 0 z) = (Rd.toZ z : ℝ) := rfl

/-- `V⁻¹ : R(k)² → R(k+1)`. -/
def Rd.ofV {k : ℕ} (z : Rd k × Rd k) : Rd (k + 1) :=
  (⟨z.1, z.2⟩ : QuadraticAlgebra (Rd k) (Rd.gen k) 0)

/-- `V : R(k+1) → R(k)²`. -/
def Rd.toV {k : ℕ} (z : Rd (k + 1)) : Rd k × Rd k :=
  (QuadraticAlgebra.re (a := Rd.gen k) (b := 0) z, QuadraticAlgebra.im (a := Rd.gen k) (b := 0) z)

@[simp] lemma Rd.toV_ofV {k : ℕ} (z : Rd k × Rd k) : Rd.toV (Rd.ofV z) = z := rfl
@[simp] lemma Rd.ofV_toV {k : ℕ} (z : Rd (k + 1)) : Rd.ofV (Rd.toV z) = z := rfl

/-- `V` as a bijection `R(k+1) ≃ R(k)²`. -/
def Rd.equivV (k : ℕ) : Rd (k + 1) ≃ Rd k × Rd k :=
  ⟨Rd.toV, Rd.ofV, Rd.ofV_toV, Rd.toV_ofV⟩

@[simp] lemma Rd.re_cast {k : ℕ} (z : Rd (k + 1)) :
    (Rd.cast (k + 1) z).re = Rd.cast k (Rd.toV z).1 := rfl
@[simp] lemma Rd.im_cast {k : ℕ} (z : Rd (k + 1)) :
    (Rd.cast (k + 1) z).im = Rd.cast k (Rd.toV z).2 := rfl

/-- A pair in `R(k)²` embedded in `Q(k)²`. -/
def Rd.castP (k : ℕ) (z : Rd k × Rd k) : Qd k × Qd k := (Rd.cast k z.1, Rd.cast k z.2)


/-! ### The operators `V` and `M` -/

section VM

variable {k : ℕ}

/-- `V_{2^{k+1}/2^k}(a) = (p₀, p₁)` with `a(X) = p₀(X²) + X p₁(X²)`. -/
def fftV (a : Qd (k + 1)) : Qd k × Qd k := (a.re, a.im)

/-- `M_{2^{k+1}/2^k}(a) = [[p₀, X p₁], [p₁, p₀]] = [V(a) V(Xa)]`. -/
def fftM (a : Qd (k + 1)) : Matrix (Fin 2) (Fin 2) (Qd k) := !![a.re, Qd.gen k * a.im; a.im, a.re]

variable {ι : Type} [Fintype ι]

/-- `V` applied coordinatewise to `y ∈ Q(k+1)^ι`, as a vector in `Q(k)^{ι × 2}`. -/
def Vvec (y : ι → Qd (k + 1)) : ι × Fin 2 → Qd k := fun ra => ![(y ra.1).re, (y ra.1).im] ra.2

/-- The two columns `V(b)` and `V(Xb)` of `M(b) ∈ Q(k)^{(ι×2) × 2}` for a column `b ∈ Q(k+1)^ι`. -/
def Mcol (b : ι → Qd (k + 1)) : (ι × Fin 2 → Qd k) × (ι × Fin 2 → Qd k) :=
  (Vvec b, Vvec fun r => Qd.gen (k + 1) * b r)

/-- **[DP16]: `V` is an isometry** for the coefficient ℓ₂ norm. -/
lemma nrm_Vvec (y : ι → Qd (k + 1)) : Qd.nrm (Vvec y) = Qd.nrm y := by
  simp only [Qd.nrm, Vvec, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Qd.ip_succ]

end VM

/-! ### Two-column bases, Gram matrices and `LDL†` -/

section Basis

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- `B · x = x₀ b₀ + x₁ b₁` for the basis `B = (b₀, b₁)` and `x ∈ Q(k)²`. -/
def bmul (B : (ι → Qd k) × (ι → Qd k)) (x : Qd k × Qd k) : ι → Qd k :=
  fun r => x.1 * B.1 r + x.2 * B.2 r

/-- The Gram matrix `B†B = [[b₀†b₀, b₀†b₁], [b₁†b₀, b₁†b₁]]`. -/
def gram (B : (ι → Qd k) × (ι → Qd k)) : Matrix (Fin 2) (Fin 2) (Qd k) :=
  !![∑ r, Qd.adj (B.1 r) * B.1 r, ∑ r, Qd.adj (B.1 r) * B.2 r;
     ∑ r, Qd.adj (B.2 r) * B.1 r, ∑ r, Qd.adj (B.2 r) * B.2 r]

@[simp] lemma gram_00 (B : (ι → Qd k) × (ι → Qd k)) : gram B 0 0 = ∑ r, Qd.adj (B.1 r) * B.1 r :=
  rfl
@[simp] lemma gram_01 (B : (ι → Qd k) × (ι → Qd k)) : gram B 0 1 = ∑ r, Qd.adj (B.1 r) * B.2 r :=
  rfl
@[simp] lemma gram_10 (B : (ι → Qd k) × (ι → Qd k)) : gram B 1 0 = ∑ r, Qd.adj (B.2 r) * B.1 r :=
  rfl
@[simp] lemma gram_11 (B : (ι → Qd k) × (ι → Qd k)) : gram B 1 1 = ∑ r, Qd.adj (B.2 r) * B.2 r :=
  rfl

/-- `LDL†` of a self-adjoint `Q = L†DL` with `L = [[1, l], [0, 1]]`: `l = Q₀₁ / Q₀₀`
(the entry `L₀₁` of Algorithm 2). -/
def ldlL (G : Matrix (Fin 2) (Fin 2) (Qd k)) : Qd k := G 0 1 * Ring.inverse (G 0 0)

/-- `D₁₁ = Q₁₁ - l† Q₀₀ l` (and `D₀₀ = Q₀₀`). -/
def ldlD1 (G : Matrix (Fin 2) (Fin 2) (Qd k)) : Qd k := G 1 1 - Qd.adj (ldlL G) * G 0 0 * ldlL G

/-- The Gram–Schmidt vector `b̃₁ = b₁ - l b₀` (and `b̃₀ = b₀`), so that `B = B̃ L`. -/
def gs1 (B : (ι → Qd k) × (ι → Qd k)) : ι → Qd k := fun r => B.2 r - ldlL (gram B) * B.1 r

lemma adj_gram00 (B : (ι → Qd k) × (ι → Qd k)) : Qd.adj (gram B 0 0) = gram B 0 0 := by
  rw [gram_00, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_mul, Qd.adj_adj, mul_comm]

lemma ldlL_mul (B : (ι → Qd k) × (ι → Qd k)) (hu : IsUnit (gram B 0 0)) :
    ldlL (gram B) * gram B 0 0 = gram B 0 1 := by
  rw [ldlL, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]

lemma adj_ldlL_mul (B : (ι → Qd k) × (ι → Qd k)) (hu : IsUnit (gram B 0 0)) :
    Qd.adj (ldlL (gram B)) * gram B 0 0 = gram B 1 0 := by
  have h := congrArg Qd.adj (ldlL_mul B hu)
  rw [map_mul, adj_gram00] at h
  rw [h, gram_01, gram_10, map_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [map_mul, Qd.adj_adj, mul_comm]

/-- **Orthogonality of the Gram–Schmidt vectors**: `Σ_r b̃₀,r b̃₁,r† = 0`. -/
lemma gs_orth (B : (ι → Qd k) × (ι → Qd k)) (hu : IsUnit (gram B 0 0)) :
    ∑ r, B.1 r * Qd.adj (gs1 B r) = 0 := by
  have h := adj_ldlL_mul B hu
  rw [gram_00, gram_10] at h
  set l := ldlL (gram B)
  have e : ∑ r, B.1 r * (Qd.adj l * Qd.adj (B.1 r)) = ∑ r, B.1 r * Qd.adj (B.2 r) :=
    calc ∑ r, B.1 r * (Qd.adj l * Qd.adj (B.1 r)) = Qd.adj l * ∑ r, Qd.adj (B.1 r) * B.1 r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r, Qd.adj (B.2 r) * B.1 r := h
      _ = ∑ r, B.1 r * Qd.adj (B.2 r) := Finset.sum_congr rfl fun r _ => by ring
  simp only [gs1, map_sub, map_mul, mul_sub, Finset.sum_sub_distrib]
  rw [e, sub_self]

/-- `b̃₁†b̃₁ = D₁₁`. -/
lemma gram_gs1 (B : (ι → Qd k) × (ι → Qd k)) (hu : IsUnit (gram B 0 0)) :
    ∑ r, Qd.adj (gs1 B r) * gs1 B r = ldlD1 (gram B) := by
  have h1 := ldlL_mul B hu
  have h2 := adj_ldlL_mul B hu
  set l := ldlL (gram B)
  have e : ∑ r, Qd.adj (gs1 B r) * gs1 B r = gram B 1 1 - l * gram B 1 0 -
      Qd.adj l * gram B 0 1 + Qd.adj l * l * gram B 0 0 := by
    simp only [gs1, gram_00, gram_01, gram_10, gram_11, map_sub, map_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [e, ldlD1, ← h1, ← h2]
  ring

/-- **[DP16]: `M(b†b) = M(b)† M(b)`**, i.e. `M(Σ_r b_r† b_r)` is the Gram matrix of `M(b)`. -/
lemma gram_Mcol (b : ι → Qd (k + 1)) : gram (Mcol b) = fftM (∑ r, Qd.adj (b r) * b r) := by
  have h := Qd.gen_mul_adj k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, gram_00, gram_01, gram_10, gram_11, Mcol,
      Vvec, fftM, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, Qd.re_sum, Qd.im_sum, Qd.re_mul, Qd.im_mul, Qd.re_adj, Qd.im_adj,
      Qd.re_gen, Qd.im_gen, Finset.mul_sum, map_mul, map_one, zero_mul, one_mul,
      zero_add] <;>
    refine Finset.sum_congr rfl fun r _ => ?_
  · linear_combination (-(Qd.adj (b r).im * (b r).im)) * h
  · linear_combination (-(Qd.adj (b r).im * (b r).re)) * h
  · ring
  · ring

omit [Fintype ι] in
/-- **[DP16]: `M(b) V(x) = V(x b)`.** -/
lemma bmul_Mcol (b : ι → Qd (k + 1)) (x : Qd (k + 1)) :
    bmul (Mcol b) (fftV x) = Vvec fun r => x * b r := by
  funext ra
  obtain ⟨r, a⟩ := ra
  fin_cases a <;> (simp [bmul, Mcol, Vvec, fftV]; try ring)

end Basis

/-! ### `ffLDL` (Algorithm 2) -/

/-- The binary tree returned by `ffLDL`: a node at level `k + 1` holds `L₀₁ ∈ Q(k+1)` and two
subtrees at level `k`; a leaf (level `0`) holds `L₀₁, D₀₀, D₁₁ ∈ Q(0) = ℝ`. -/
inductive FFTree : ℕ → Type
  | leaf (l d0 d1 : Qd 0) : FFTree 0
  | node {k : ℕ} (l : Qd (k + 1)) (T0 T1 : FFTree k) : FFTree (k + 1)

/-- **Algorithm 2, `ffLDL†(Q)`.** `(L₀₁, D₀₀, D₁₁) ← LDL†(Q)`; at the bottom level the children
are `D₀₀, D₁₁`, otherwise `ffLDL†(M(D₀₀))` and `ffLDL†(M(D₁₁))`. -/
def ffLDL : (k : ℕ) → Matrix (Fin 2) (Fin 2) (Qd k) → FFTree k
  | 0, G => .leaf (ldlL G) (G 0 0) (ldlD1 G)
  | k + 1, G => .node (ldlL G) (ffLDL k (fftM (G 0 0))) (ffLDL k (fftM (ldlD1 G)))

/-- The `LDL†` decompositions computed by `ffLDL†(Q)` exist: every `D₀₀` met in the recursion is
invertible, and the leaves `D₀₀, D₁₁` are positive. For `Q = B†B` positive definite this holds
(`ldlOk_of_posDef`). -/
def LDLOk : (k : ℕ) → Matrix (Fin 2) (Fin 2) (Qd k) → Prop
  | 0, G => 0 < Qd.toR (G 0 0) ∧ 0 < Qd.toR (ldlD1 G)
  | k + 1, G => IsUnit (G 0 0) ∧ LDLOk k (fftM (G 0 0)) ∧ LDLOk k (fftM (ldlD1 G))

lemma LDLOk.isUnit {k : ℕ} {G : Matrix (Fin 2) (Fin 2) (Qd k)} (h : LDLOk k G) :
    IsUnit (G 0 0) := by
  cases k with
  | zero =>
    have h0 : Qd.toR (G 0 0) ≠ 0 := h.1.ne'
    let u : ℝ := (Qd.toR (G 0 0))⁻¹
    exact ⟨⟨G 0 0, u, mul_inv_cancel₀ h0, inv_mul_cancel₀ h0⟩, rfl⟩
  | succ k => exact h.1

end Falcon
