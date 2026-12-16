import FalconProof.Lattice.Lemma9

/-!
# Corollary 2: Rényi uniformity for NTRU

* `ntruLat h = Λ_{h,q}`, the NTRU lattice `{(u, v) ∈ R² : u + v·h ≡ 0 mod q}` in the coefficient
  embedding (`mem_ntruLat_iff`), written as `Λ⊥(A)` for `A = [I | A(h)]` (the paper's notation
  `Λ_{h,q} = Λ⊥(A)`); its volume is `q^n` (`covolume_ntruLat`).
* `cor2`: for `s ≥ η_ε(Λ_{h,q})`, `R_a(U(R_q) ‖ Q) ≤ 1 + 2aε²/(1-ε)²`, where `Q` is the law of
  `u + v·h mod q` for `u, v ← D_{R,s}`.

As in the paper, the proof writes `u + h·v` as `A (u, v)` with `A = [I | A(h)]` (Lemma 1,
`equivFun_ntruEval`); the identity block makes the columns of `A` generate `ℤ_q^n`, so Lemma 9
applies.
-/

open Real Finset Matrix ZLattice

noncomputable section

namespace Falcon

variable (n : ℕ) [NeZero n] (q : ℕ) [NeZero q] [Fact (1 < q)]

/-- The NTRU lattice `Λ_{h,q} = Λ⊥([I | A(h)]) ⊆ ℝ^{2n}` (Definition 5). -/
abbrev ntruLat (h : Rq n q) : Submodule ℤ (Fin n ⊕ Fin n → ℝ) := qaryLat (ntruMat n q h)

/-- `Λ_{h,q}` is the coefficient embedding of `{(u, v) ∈ R² : u + v·h ≡ 0 mod q}`. -/
lemma mem_ntruLat_iff (h : Rq n q) (x : Fin n ⊕ Fin n → ℝ) :
    x ∈ ntruLat n q h ↔ ∃ y : Fin n ⊕ Fin n → ℤ, zcast y = x ∧
      coeffEmb n q (y ∘ Sum.inl) + coeffEmb n q (y ∘ Sum.inr) * h = 0 := by
  have e : ∀ y : Fin n ⊕ Fin n → ℤ, synd (ntruMat n q h) y = 0 ↔
      coeffEmb n q (y ∘ Sum.inl) + coeffEmb n q (y ∘ Sum.inr) * h = 0 := fun y => by
    rw [← equivFun_ntruEval, LinearEquiv.map_eq_zero_iff, ntruEval, mul_comm h]
  change (∃ y, zcast y = x ∧ synd (ntruMat n q h) y = 0) ↔ _
  simp only [e]

/-- `det(Λ_{h,q}) = q^n`. -/
theorem covolume_ntruLat (h : Rq n q) : covolume (ntruLat n q h) = (q : ℝ) ^ n :=
  covolume_qaryLat _ (synd_ntruMat_surjective n q h)

/-- **Corollary 2 (Rényi uniformity for NTRU).** Let `h ∈ R_q`, `a ∈ [2, ∞)`, `ε ∈ (0, 1/2)`,
`s ≥ η_ε(Λ_{h,q})`, `P = U(R_q)`, and `Q` the distribution of `u + v·h mod q` where
`u, v ← D_{R,s}` (`ntruEval n q h (u, v) = u + h·v`, for `(u, v) ← D_{ℤ^{2n},s}`). Then
`R_a(P ‖ Q) ≤ 1 + 2aε²/(1-ε)²`. -/
theorem cor2 (h : Rq n q) {s ε a : ℝ} (hs : 0 < s) (ha : 2 ≤ a) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hη : smoothingL (ntruLat n q h) ε ≤ s) :
    prenyi a (FinDist.uniform (Rq n q)).toPMF (syndromeDist hs (ntruEval n q h)).toPMF ≤
      ENNReal.ofReal (1 + 2 * a * ε ^ 2 / (1 - ε) ^ 2) := by
  -- by Lemma 1, the coefficient vector of `u + h·v` is `A (u, v)` with `A = [I | A(h)]`
  set e := (coeffBasis n (ZMod q)).equivFun.toEquiv
  have hfe : e ∘ ntruEval n q h = synd (ntruMat n q h) := funext (equivFun_ntruEval n q h)
  rw [← prenyi_uniform_syndromeDist_equiv e hs, hfe]
  -- the identity block: the columns of `A` generate `ℤ_q^n`
  have hA := (span_col_eq_top_iff (ntruMat n q h)).2 (synd_ntruMat_surjective n q h)
  exact lemma9 (ntruMat n q h) hA hs ha hε hε1 hη

end Falcon
