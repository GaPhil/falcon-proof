import FalconProof.Lattice.Gaussian

/-!
# The NTRU ring `R_q = ℤ_q[X]/(Xⁿ + 1)`, Definition 3 and Lemma 1

* `Rq n q := AdjoinRoot (Xⁿ + 1)` over `ZMod q`, with its coefficient basis
  `1, X, …, X^{n-1}` (`coeffBasis`).
* Definition 3: the anticirculant matrix `A(f)` (`anticirc`), defined as the matrix of
  multiplication by `f` in the coefficient basis; `anticirc_apply` gives its entries
  `f_{i-j}` (`i ≥ j`) and `-f_{n+i-j}` (`i < j`), with `f_i = polyCoeff n f i`.
* Lemma 1 (`lemma1`): `A(f) + A(g) = A(f + g)` and `A(f) · A(g) = A(f · g)`.
* `coeffEmb`: the coefficient embedding `ℤⁿ → R_q` (reduction mod `q`).
* `ntruEval h (u, v) = u + h · v mod q`, the NTRU preimage-sampleable function `f_h`.
* `ntruMat h = [I | A(h)]`, with `equivFun_ntruEval`: the coefficient vector of `u + h·v` is
  `A (u, v) mod q`. Corollary 2 is `cor2` in `Lattice/Cor2.lean`.
-/

open Polynomial Finset Real Matrix

noncomputable section

namespace Falcon

variable (n : ℕ) [NeZero n]

/-- `Xⁿ + 1`. -/
abbrev ntruPoly (R : Type*) [CommRing R] : R[X] := X ^ n + C 1

lemma ntruPoly_monic (R : Type*) [CommRing R] : (ntruPoly n R).Monic :=
  monic_X_pow_add_C _ (NeZero.ne n)

omit [NeZero n] in
lemma ntruPoly_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (ntruPoly n R).natDegree = n := natDegree_X_pow_add_C

/-- The coefficient basis `1, X, …, X^{n-1}` of `R[X]/(Xⁿ+1)`. -/
def coeffBasis (R : Type*) [CommRing R] [Nontrivial R] :
    Module.Basis (Fin n) R (AdjoinRoot (ntruPoly n R)) :=
  (AdjoinRoot.powerBasis' (ntruPoly_monic n R)).basis.reindex
    (finCongr (ntruPoly_natDegree n R))

/-- The anticirculant matrix `A(f)` of Definition 3, as the matrix of `y ↦ f · y` in the
coefficient basis; `anticirc_apply` shows that its entries are those of Definition 3. -/
def anticirc (R : Type*) [CommRing R] [Nontrivial R] :
    AdjoinRoot (ntruPoly n R) →ₐ[R] Matrix (Fin n) (Fin n) R :=
  Algebra.leftMulMatrix (coeffBasis n R)

/-- The `i`-th coefficient `f_i` of `f ∈ R[X]/(Xⁿ+1)` (coefficient embedding). -/
def polyCoeff {R : Type*} [CommRing R] [Nontrivial R] (f : AdjoinRoot (ntruPoly n R)) (i : Fin n) :
    R :=
  (coeffBasis n R).repr f i

section Lemma1

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- The `j`-th basis vector is `Xʲ`. -/
lemma coeffBasis_apply_pow (j : Fin n) :
    coeffBasis n R j = AdjoinRoot.root (ntruPoly n R) ^ (j : ℕ) := by
  simp only [coeffBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

omit [NeZero n] [Nontrivial R] in
/-- `Xⁿ = -1`. -/
lemma root_pow_n_eq : AdjoinRoot.root (ntruPoly n R) ^ n = -1 := by
  have h := AdjoinRoot.eval₂_root (ntruPoly n R)
  simp only [ntruPoly, eval₂_add, eval₂_X_pow, map_one, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `Xᵐ = ∓X^{m mod n}` in the coefficient basis, for `m < 2n`. -/
lemma repr_root_pow (m : ℕ) (hm : m < 2 * n) (i : Fin n) :
    (coeffBasis n R).repr (AdjoinRoot.root (ntruPoly n R) ^ m) i =
      if m < n then (if (i : ℕ) = m then 1 else 0) else -(if (i : ℕ) + n = m then 1 else 0) := by
  split_ifs with h1 h2 h2
  · rw [show m = ((⟨m, h1⟩ : Fin n) : ℕ) from rfl, ← coeffBasis_apply_pow, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_left (Fin.ext h2.symm)]
  · rw [show m = ((⟨m, h1⟩ : Fin n) : ℕ) from rfl, ← coeffBasis_apply_pow, Module.Basis.repr_self,
      Finsupp.single_apply, ite_eq_right (fun h => h2 (congrArg Fin.val h).symm)]
  · have hm' : m - n < n := by omega
    rw [show m = n + ((⟨m - n, hm'⟩ : Fin n) : ℕ) by simp; omega, pow_add, root_pow_n_eq,
      neg_one_mul, ← coeffBasis_apply_pow, map_neg, Module.Basis.repr_self, Finsupp.neg_apply,
      Finsupp.single_apply, ite_eq_left (Fin.ext (by simp; omega))]
  · have hm' : m - n < n := by omega
    rw [show m = n + ((⟨m - n, hm'⟩ : Fin n) : ℕ) by simp; omega, pow_add, root_pow_n_eq,
      neg_one_mul, ← coeffBasis_apply_pow, map_neg, Module.Basis.repr_self, Finsupp.neg_apply,
      Finsupp.single_apply,
      ite_eq_right (fun h => h2 (by have := congrArg Fin.val h; simp at this; omega))]

/-- **Definition 3.** The `(i, j)` entry of `A(f)` is `f_{i-j}` for `i ≥ j` and `-f_{n+i-j}`
for `i < j`. -/
theorem anticirc_apply (f : AdjoinRoot (ntruPoly n R)) (i j : Fin n) :
    anticirc n R f i j = if h : j ≤ i then polyCoeff n f ⟨i - j, by omega⟩
      else -polyCoeff n f ⟨n + i - j, by omega⟩ := by
  rw [anticirc, Algebra.leftMulMatrix_eq_repr_mul]
  conv_lhs => rw [← (coeffBasis n R).sum_repr f]
  rw [sum_mul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul, coeffBasis_apply_pow,
    ← pow_add]
  have hT : ∀ k : Fin n, (coeffBasis n R).repr (AdjoinRoot.root (ntruPoly n R) ^ ((k : ℕ) + j)) i =
      if (k : ℕ) + j < n then (if (i : ℕ) = k + j then 1 else 0)
        else -(if (i : ℕ) + n = k + j then 1 else 0) := fun k =>
    repr_root_pow n R _ (by omega) i
  simp_rw [hT]
  split_ifs with hji
  · rw [Finset.sum_eq_single ⟨i - j, by omega⟩]
    · simp only [polyCoeff]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_one]
    · intro k _ hk
      have : (k : ℕ) ≠ i - j := fun h => hk (Fin.ext h)
      split_ifs <;> first | (exfalso; omega) | simp
    · simp
  · rw [Finset.sum_eq_single ⟨n + i - j, by omega⟩]
    · simp only [polyCoeff]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), mul_neg, mul_one]
    · intro k _ hk
      have : (k : ℕ) ≠ n + i - j := fun h => hk (Fin.ext h)
      split_ifs <;> first | (exfalso; omega) | simp
    · simp

/-- **Lemma 1.** For `f, g ∈ R[X]/(Xⁿ + 1)`, `A(f) + A(g) = A(f + g)` and
`A(f) · A(g) = A(f · g)`. -/
theorem lemma1 (f g : AdjoinRoot (ntruPoly n R)) :
    anticirc n R f + anticirc n R g = anticirc n R (f + g) ∧
      anticirc n R f * anticirc n R g = anticirc n R (f * g) :=
  ⟨(map_add _ f g).symm, (map_mul _ f g).symm⟩

end Lemma1

variable (q : ℕ) [NeZero q] [Fact (1 < q)]

instance : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (Fact.out : 1 < q).ne'

/-- `R_q = ℤ_q[X]/(Xⁿ + 1)`. -/
abbrev Rq := AdjoinRoot (ntruPoly n (ZMod q))

instance : Fintype (Rq n q) :=
  Fintype.ofEquiv (Fin n → ZMod q) (coeffBasis n (ZMod q)).equivFun.symm

instance : DecidableEq (Rq n q) := Classical.decEq _

/-- Coefficient embedding `ℤⁿ → R_q`, `x ↦ ∑ (xᵢ mod q) Xⁱ`. -/
def coeffEmb (x : Fin n → ℤ) : Rq n q :=
  (coeffBasis n (ZMod q)).equivFun.symm fun i => (x i : ZMod q)

/-- The NTRU function `f_h(u, v) = u + h · v mod q` on `ℤⁿ × ℤⁿ ≅ ℤ^(Fin n ⊕ Fin n)`. -/
def ntruEval (h : Rq n q) (x : Fin n ⊕ Fin n → ℤ) : Rq n q :=
  coeffEmb n q (x ∘ Sum.inl) + h * coeffEmb n q (x ∘ Sum.inr)

/-- The matrix `A = [I | A(h)] ∈ ℤ_q^{n×2n}`, with `Λ_{h,q} = Λ⊥(A)`. -/
def ntruMat (h : Rq n q) : Matrix (Fin n) (Fin n ⊕ Fin n) (ZMod q) :=
  Matrix.fromCols 1 (anticirc n (ZMod q) h)

/-- By Lemma 1, the coefficient vector of `u + h·v` is `A (u, v) mod q`. -/
lemma equivFun_ntruEval (h : Rq n q) (x : Fin n ⊕ Fin n → ℤ) :
    (coeffBasis n (ZMod q)).equivFun (ntruEval n q h x) = synd (ntruMat n q h) x := by
  have hc : ∀ v : Fin n → ℤ, (coeffBasis n (ZMod q)).repr (coeffEmb n q v) =
      fun i => (v i : ZMod q) := fun v => by
    rw [← Module.Basis.equivFun_apply, coeffEmb, LinearEquiv.apply_symm_apply]
  -- the coefficient vector of `f` is `A(f)` applied to the coefficient vector of `1`
  have hA : ∀ f : Rq n q, ⇑((coeffBasis n (ZMod q)).repr f) =
      anticirc n (ZMod q) f *ᵥ ⇑((coeffBasis n (ZMod q)).repr 1) := fun f => by
    rw [anticirc, Algebra.leftMulMatrix_mulVec_repr, mul_one]
  -- Lemma 1: `A(u + h·v) = A(u) + A(h) · A(v)`
  set u := coeffEmb n q (x ∘ Sum.inl)
  set v := coeffEmb n q (x ∘ Sum.inr)
  rw [Module.Basis.equivFun_apply, ntruEval, hA, ← (lemma1 n (ZMod q) u (h * v)).1,
    ← (lemma1 n (ZMod q) h v).2, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← hA, ← hA, hc, hc,
    synd, ntruMat, Matrix.fromCols_mulVec, Matrix.one_mulVec]
  rfl

end Falcon
