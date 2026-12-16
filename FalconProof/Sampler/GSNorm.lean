import FalconProof.Sampler.PosDef
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The leaves of `ffLDL(B†B)` are the squared Gram–Schmidt norms of `M_{2^k/1}(B)`

* `vR k a = V_{2^k/1}(a) ∈ ℝ^{2^k}`, defined recursively: `V_{2^{k+1}/1}(a)` is
  `V_{2^k/1}` applied to both entries of `V_{2^{k+1}/2^k}(a) = (p₀, p₁)`. `ip_eq_vR`: the
  coefficient inner product is the dot product of these vectors.
* `Mml k a = M_{2^k/1}(a) ∈ ℝ^{2^k × 2^k}`: `M_{2^k/2^{k-1}}(a)` with `M_{2^{k-1}/1}` applied to
  each entry. `Mml_mulVec`: `M_{2^k/1}(a) V_{2^k/1}(x) = V_{2^k/1}(a x)` (the multi-level form of
  `V(ab) = M(a) V(b)`).
* `MB B = M_{2^k/1}(B) = [M_{2^k/1}(b₀) | M_{2^k/1}(b₁)]`, with columns `MBcol B` in `ℝ^{ι × 2^k}`.
* `gramSchmidt_eq_of`: the Gram–Schmidt vectors (`InnerProductSpace.gramSchmidt`, the formula
  `b̃_i = b_i - Σ_{j<i} ⟨b_i, b̃_j⟩/⟨b̃_j, b̃_j⟩ b̃_j`) are the unique orthogonal family `u` with
  `b_i - u_i ∈ span(b_j : j < i)`.
* `leaves k T`: the leaves `D_1, …, D_{2n}` of `T`, left to right.
* `gsCols`, `gsCols_spec`, `gramSchmidt_MBcol`, `gs_leaves` (the paper's remark after
  Algorithm 2): by induction along the tree, `M_{2^k/1}(B) = B̃_n L_n` with `L_n` unit upper
  triangular and `B̃_n† B̃_n = Diag(D_1, …, D_{2n})` for the leaves `D_i` of `ffLDL(B†B)`; so
  `B̃_n` is the Gram–Schmidt matrix of `M_{2^k/1}(B)` and `‖b̃_i‖₂² = D_i`.
* `gsNormM B = ‖M_{2^k/1}(B)‖_GS = max_i ‖b̃_i‖₂`, and `sqrt_leaves_le`: `√D_i ≤ ‖B‖_GS`.

The column order of Definition 7:
* `bitRev k = σ_k`, the bit-reversal permutation of `Fin (2^k)`; `vR_eq_coefR`:
  `V_{2^k/1}(a)_j = a_{σ_k(j)}` (the coefficient of `X^{σ_k(j)}`), and
  `β_eq_gen_pow`: `β_e = X^{σ_k(e)}`.
* `natCol B`: the columns `X^j b_c` (`c ∈ {0, 1}`, `j < 2^k`) of `M_{2^k/1}(B)` in the natural
  order, as coefficient vectors (`cvec`). `MBcol_eq_natCol`: `MBcol B` is `natCol B` with the
  columns inside each block permuted by `σ_k` (`blockPerm`) and the rows permuted by `σ_k`
  (`rowPerm`, an isometry).
* `iSup_gramSchmidt_blockPerm`: if a linear isometry `X` acts on each block as the negacyclic
  shift, the maximum Gram–Schmidt norm does not depend on the order inside each block.
* `gsNormM_eq_natCol`: `gsNormM B = max_i ‖ñ_i‖₂` for the Gram–Schmidt vectors `ñ_i` of
  `natCol B`, i.e. `‖B‖_GS` of Definition 7 with the natural column order.
-/

open Finset InnerProductSpace
open scoped Matrix

noncomputable section

namespace Falcon

/-! ### Uniqueness of the Gram–Schmidt vectors -/

section GSUnique

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- If `u` is orthogonal and `f_i - u_i ∈ span(f_j : j < i)` for all `i`, then `u` is the
Gram–Schmidt orthogonalisation of `f`. -/
theorem gramSchmidt_eq_of (f u : Fin n → E) (hu : ∀ i j, i ≠ j → inner ℝ (u i) (u j) = 0)
    (hfu : ∀ i, f i - u i ∈ Submodule.span ℝ (f '' Set.Iio i)) (i : Fin n) :
    gramSchmidt ℝ f i = u i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    set K := Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio i)
    have hK : K = Submodule.span ℝ (f '' Set.Iio i) := span_gramSchmidt_Iio ℝ f i
    have himg : gramSchmidt ℝ f '' Set.Iio i = u '' Set.Iio i :=
      Set.image_congr fun j hj => ih j hj
    -- `f i - gramSchmidt f i ∈ K`
    have h1 : f i - gramSchmidt ℝ f i ∈ K := by
      rw [gramSchmidt_def' ℝ f i, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Submodule.starProjection_singleton]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)
    set w := u i - gramSchmidt ℝ f i
    have hw : w ∈ K := by
      have : w = (f i - gramSchmidt ℝ f i) - (f i - u i) := by simp [w]
      rw [this]
      exact Submodule.sub_mem _ h1 (hK ▸ hfu i)
    have hort : K ⟂ Submodule.span ℝ {w} := by
      rw [Submodule.isOrtho_span]
      rintro x ⟨j, hj, rfl⟩ v rfl
      simp only [w, inner_sub_right]
      rw [ih j hj, hu j i (ne_of_lt hj), ← ih j hj,
        gramSchmidt_orthogonal ℝ f (ne_of_lt hj), sub_zero]
    have h0 : inner ℝ w w = 0 := hort.inner_eq hw (Submodule.mem_span_singleton_self w)
    have : w = 0 := inner_self_eq_zero.1 h0
    exact (sub_eq_zero.1 this).symm

end GSUnique

/-! ### `V_{2^k/1}` and `M_{2^k/1}` -/

/-- The index `b · 2^k + i` of `Fin (2^(k+1))` (top component first). -/
def pc (k : ℕ) : Fin 2 × Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 2 k).symm)

lemma pc_val (k : ℕ) (b : Fin 2) (i : Fin (2 ^ k)) :
    ((pc k (b, i) : Fin (2 ^ (k + 1))) : ℕ) = i + 2 ^ k * b := rfl

lemma pc_lt_pc_same {k : ℕ} (b : Fin 2) (i j : Fin (2 ^ k)) :
    pc k (b, i) < pc k (b, j) ↔ i < j := by
  rw [Fin.lt_def, Fin.lt_def, pc_val, pc_val]; omega

lemma pc_zero_lt_one {k : ℕ} (i j : Fin (2 ^ k)) : pc k (0, i) < pc k (1, j) := by
  rw [Fin.lt_def, pc_val, pc_val]; simp; omega

lemma sum_pc {M : Type*} [AddCommMonoid M] (k : ℕ) (g : Fin (2 ^ (k + 1)) → M) :
    ∑ j, g j = ∑ b : Fin 2, ∑ i : Fin (2 ^ k), g (pc k (b, i)) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (pc k) _ _ fun _ => rfl).symm

variable {k : ℕ}

/-- `V_{2^k/1} : Q(k) → ℝ^{2^k}`. -/
def vR : (k : ℕ) → Qd k → Fin (2 ^ k) → ℝ
  | 0, x => fun _ => Qd.toR x
  | k + 1, x => fun j => vR k (![x.re, x.im] ((pc k).symm j).1) ((pc k).symm j).2

lemma vR_pc (x : Qd (k + 1)) (b : Fin 2) (i : Fin (2 ^ k)) :
    vR (k + 1) x (pc k (b, i)) = vR k (![x.re, x.im] b) i := by
  simp [vR]

lemma vR_add : ∀ (k : ℕ) (x y : Qd k), vR k (x + y) = vR k x + vR k y
  | 0, x, y => funext fun _ => map_add Qd.toR x y
  | k + 1, x, y => funext fun j => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    rw [Pi.add_apply, vR_pc, vR_pc, vR_pc]
    fin_cases b <;> simp [vR_add k]

lemma vR_zero : ∀ (k : ℕ), vR k 0 = 0
  | 0 => funext fun _ => map_zero Qd.toR
  | k + 1 => funext fun j => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    rw [vR_pc]
    fin_cases b <;> simp [vR_zero k]

lemma vR_sub (x y : Qd k) : vR k (x - y) = vR k x - vR k y := by
  rw [eq_sub_iff_add_eq, ← vR_add, sub_add_cancel]

/-- `⟨a, b⟩ = V_{2^k/1}(a) · V_{2^k/1}(b)`. -/
theorem ip_eq_vR : ∀ (k : ℕ) (a b : Qd k), Qd.ip a b = ∑ j, vR k a j * vR k b j
  | 0, a, b => by rw [Fintype.sum_unique]; rfl
  | k + 1, a, b => by
    rw [Qd.ip_succ, sum_pc]
    simp only [vR_pc, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ip_eq_vR k]

/-- The scalars `ℝ ⊂ Q(k)`. -/
def ofR : (k : ℕ) → ℝ → Qd k
  | 0, c => c
  | k + 1, c => Qd.mk (ofR k c) 0

lemma vR_ofR_mul : ∀ (k : ℕ) (c : ℝ) (x : Qd k), vR k (ofR k c * x) = c • vR k x
  | 0, c, x => funext fun _ => rfl
  | k + 1, c, x => funext fun j => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    rw [Pi.smul_apply, vR_pc, vR_pc]
    fin_cases b
    · simp [ofR, vR_ofR_mul k]
    · simp [ofR, vR_ofR_mul k]

/-- The elements `β_e ∈ Q(k)` with `V_{2^k/1}(β_e) = δ_e`. -/
def β : (k : ℕ) → Fin (2 ^ k) → Qd k
  | 0, _ => 1
  | k + 1, j => ![Qd.mk (β k ((pc k).symm j).2) 0, Qd.mk 0 (β k ((pc k).symm j).2)]
      ((pc k).symm j).1

lemma β_pc (b : Fin 2) (i : Fin (2 ^ k)) :
    β (k + 1) (pc k (b, i)) = ![Qd.mk (β k i) 0, Qd.mk 0 (β k i)] b := by
  simp [β]

/-- `y = Σ_e V_{2^k/1}(y)_e β_e`. -/
theorem expand : ∀ (k : ℕ) (y : Qd k), y = ∑ e, ofR k (vR k y e) * β k e
  | 0, y => by
    rw [Fintype.sum_unique, show β 0 default = 1 from rfl, mul_one]
    rfl
  | k + 1, y => by
    rw [sum_pc, Fin.sum_univ_two]
    simp only [β_pc, vR_pc, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Qd.ext ?_ ?_ <;>
      simp only [Qd.re_add, Qd.im_add, Qd.re_sum, Qd.im_sum, Qd.re_mul, Qd.im_mul, ofR,
        Qd.re_mk, Qd.im_mk, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    · exact expand k y.re
    · exact expand k y.im

/-- `M_{2^k/1}(a)`. -/
def Mml : (k : ℕ) → Qd k → Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ
  | 0, a => fun _ _ => Qd.toR a
  | k + 1, a => fun i j =>
    Mml k (fftM a ((pc k).symm i).1 ((pc k).symm j).1) ((pc k).symm i).2 ((pc k).symm j).2

lemma Mml_pc (a : Qd (k + 1)) (b c : Fin 2) (i j : Fin (2 ^ k)) :
    Mml (k + 1) a (pc k (b, i)) (pc k (c, j)) = Mml k (fftM a b c) i j := by
  simp [Mml]

/-- `V(ab)_b = Σ_c M(a)_{bc} V(b)_c`. -/
lemma fftV_mul_comp (a x : Qd (k + 1)) (b : Fin 2) :
    ![(a * x).re, (a * x).im] b = ∑ c, fftM a b c * ![x.re, x.im] c := by
  fin_cases b <;> (simp [Fin.sum_univ_two, fftM]; try ring)

lemma vR_sum (s : Finset (Fin 2)) (g : Fin 2 → Qd k) :
    ∑ c ∈ s, vR k (g c) = vR k (∑ c ∈ s, g c) := by
  induction s using Finset.induction_on with
  | empty => simp [vR_zero]
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, ih, vR_add]

/-- **`M_{2^k/1}(a) V_{2^k/1}(x) = V_{2^k/1}(a x)`.** -/
theorem Mml_mulVec : ∀ (k : ℕ) (a x : Qd k), Mml k a *ᵥ vR k x = vR k (a * x)
  | 0, a, x => funext fun _ => by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique]
    exact (map_mul Qd.toR a x).symm
  | k + 1, a, x => funext fun j => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_pc, vR_pc, fftV_mul_comp]
    have h : ∀ c, ∑ j', Mml (k + 1) a (pc k (b, i)) (pc k (c, j')) * vR (k + 1) x (pc k (c, j')) =
        vR k (fftM a b c * ![x.re, x.im] c) i := fun c => by
      simp only [Mml_pc, vR_pc, ← Mml_mulVec k]
      rfl
    simp only [h]
    rw [← Finset.sum_apply, vR_sum]

lemma vR_β : ∀ (k : ℕ) (e : Fin (2 ^ k)), vR k (β k e) = Pi.single e 1
  | 0, e => funext fun j => by
    rw [Subsingleton.elim j e, Pi.single_eq_same]; exact map_one Qd.toR
  | k + 1, j => funext fun j' => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    obtain ⟨⟨b', i'⟩, rfl⟩ := (pc k).surjective j'
    rw [β_pc, vR_pc]
    by_cases hb : b' = b
    · subst hb
      fin_cases b' <;> simp [vR_β k, Pi.single_apply, (pc k).injective.eq_iff]
    · have : pc k (b', i') ≠ pc k (b, i) := fun h => hb (congrArg Prod.fst ((pc k).injective h))
      rw [Pi.single_eq_of_ne this]
      fin_cases b <;> fin_cases b' <;> simp_all [vR_zero]

lemma Mml_col (a : Qd k) (e i : Fin (2 ^ k)) : Mml k a i e = vR k (a * β k e) i := by
  rw [← Mml_mulVec, vR_β, Matrix.mulVec_single_one]
  rfl

/-! ### The real matrix `M_{2^k/1}(B)` -/

variable {ι : Type} [Fintype ι]

/-- `M_{2^k/1}(B) = [M_{2^k/1}(b₀) | M_{2^k/1}(b₁)] ∈ ℝ^{(ι × 2^k) × 2^{k+1}}`. -/
def MB (B : (ι → Qd k) × (ι → Qd k)) : Matrix (ι × Fin (2 ^ k)) (Fin (2 ^ (k + 1))) ℝ :=
  fun ri col => Mml k (![B.1, B.2] ((pc k).symm col).1 ri.1) ri.2 ((pc k).symm col).2

/-- The vector of `ℝ^{ι × 2^k}` of `x ∈ Q(k)^ι`. -/
def rv (x : ι → Qd k) : EuclideanSpace ℝ (ι × Fin (2 ^ k)) :=
  WithLp.toLp 2 fun ri => vR k (x ri.1) ri.2

/-- The columns of `M_{2^k/1}(B)`. -/
def MBcol (B : (ι → Qd k) × (ι → Qd k)) (col : Fin (2 ^ (k + 1))) :
    EuclideanSpace ℝ (ι × Fin (2 ^ k)) :=
  WithLp.toLp 2 fun ri => MB B ri col

omit [Fintype ι] in
lemma MBcol_pc (B : (ι → Qd k) × (ι → Qd k)) (c : Fin 2) (e : Fin (2 ^ k)) :
    MBcol B (pc k (c, e)) = rv fun r => ![B.1, B.2] c r * β k e := by
  simp only [MBcol, MB, rv, Equiv.symm_apply_apply, Mml_col]

lemma inner_rv (x y : ι → Qd k) : inner ℝ (rv x) (rv y) = ∑ r, Qd.ip (x r) (y r) := by
  simp only [rv, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial,
    Fintype.sum_prod_type, ip_eq_vR]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma norm_rv_sq (x : ι → Qd k) : ‖rv x‖ ^ 2 = Qd.nrm x := by
  rw [← real_inner_self_eq_norm_sq, inner_rv]; rfl

omit [Fintype ι] in
lemma rv_add (x y : ι → Qd k) : rv (x + y) = rv x + rv y := by
  simp only [rv, Pi.add_apply, vR_add, ← WithLp.toLp_add]; rfl

omit [Fintype ι] in
lemma rv_sub (x y : ι → Qd k) : rv (x - y) = rv x - rv y := by
  rw [eq_sub_iff_add_eq, ← rv_add, sub_add_cancel]

omit [Fintype ι] in
lemma rv_ofR (c : ℝ) (x : ι → Qd k) : rv (fun r => ofR k c * x r) = c • rv x := by
  simp only [rv, vR_ofR_mul, ← WithLp.toLp_smul]; rfl

omit [Fintype ι] in
lemma rv_sum (s : Finset (Fin (2 ^ k))) (g : Fin (2 ^ k) → ι → Qd k) :
    rv (fun r => ∑ e ∈ s, g e r) = ∑ e ∈ s, rv (g e) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp only [rv, vR_zero]; rfl
  | insert e s he ih =>
    simp only [Finset.sum_insert he]
    rw [← ih, ← rv_add]; rfl

omit [Fintype ι] in
/-- `rv(b y) ∈ span(rv(b β_e))` for every `y ∈ Q(k)`. -/
lemma rv_mul_mem_span (b : ι → Qd k) (y : Qd k) :
    rv (fun r => b r * y) ∈ Submodule.span ℝ (Set.range fun e => rv fun r => b r * β k e) := by
  have h : (fun r => b r * y) = fun r => ∑ e, ofR k (vR k y e) * (b r * β k e) := by
    funext r
    conv_lhs => rw [expand k y]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h, rv_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [rv_ofR]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)

/-- Real orthogonality from orthogonality over `Q(k)`: if `Σ_r u_r v_r† = 0`, then
`⟨rv(u y), rv(v y')⟩ = 0`. -/
lemma inner_rv_orth (u v : ι → Qd k) (h : ∑ r, u r * Qd.adj (v r) = 0) (y y' : Qd k) :
    inner ℝ (rv fun r => u r * y) (rv fun r => v r * y') = 0 := by
  rw [inner_rv]
  unfold Qd.ip
  rw [← map_sum]
  have : ∑ r, u r * y * Qd.adj (v r * y') = y * Qd.adj y' * ∑ r, u r * Qd.adj (v r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [map_mul]; ring
  rw [this, h, mul_zero, map_zero]

lemma inner_rv_orth' (u v : ι → Qd k) (h : ∑ r, u r * Qd.adj (v r) = 0) :
    inner ℝ (rv u) (rv v) = 0 := by
  have e : ∀ w : ι → Qd k, w = fun r => w r * 1 := fun w => funext fun r => (mul_one _).symm
  rw [e u, e v]
  exact inner_rv_orth u v h 1 1

/-! ### Passing from level `k + 1` to level `k` -/

/-- `ι × 2^{k+1} ≃ (ι × 2) × 2^k`, `(r, b·2^k + i) ↦ ((r, b), i)`. -/
def rowEquiv (ι : Type) (k : ℕ) : ι × Fin (2 ^ (k + 1)) ≃ (ι × Fin 2) × Fin (2 ^ k) :=
  ((Equiv.refl ι).prodCongr (pc k).symm).trans (Equiv.prodAssoc ι (Fin 2) (Fin (2 ^ k))).symm

/-- The isometry `ℝ^{ι × 2^{k+1}} ≃ ℝ^{(ι × 2) × 2^k}` that rewrites `V_{2^{k+1}/1}` as
`V_{2^k/1} ∘ V`. -/
def Tr (ι : Type) [Fintype ι] (k : ℕ) :
    EuclideanSpace ℝ (ι × Fin (2 ^ (k + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ((ι × Fin 2) × Fin (2 ^ k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (rowEquiv ι k)

lemma Tr_rv (y : ι → Qd (k + 1)) : Tr ι k (rv y) = rv (Vvec y) := by
  apply (WithLp.equiv 2 _).injective
  funext x
  obtain ⟨⟨r, a⟩, i⟩ := x
  simp only [Tr, LinearIsometryEquiv.piLpCongrLeft_apply, rv, Vvec, WithLp.equiv_apply,
    Equiv.piCongrLeft'_apply, rowEquiv, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm]
  rw [vR_pc]
  rfl

lemma Tr_col (b : ι → Qd (k + 1)) (e : Fin (2 ^ (k + 1))) :
    Tr ι k (rv fun r => b r * β (k + 1) e) = MBcol (Mcol b) e := by
  obtain ⟨⟨a, e'⟩, rfl⟩ := (pc k).surjective e
  rw [Tr_rv, MBcol_pc, β_pc]
  congr 1
  funext ra
  obtain ⟨r, a'⟩ := ra
  fin_cases a <;> fin_cases a' <;> simp [Vvec, Mcol]

lemma symm_mem_span {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E ≃ₗᵢ[ℝ] F) {α : Type*} (g : α → F)
    (s : Set α) {x : F} (h : x ∈ Submodule.span ℝ (g '' s)) :
    T.symm x ∈ Submodule.span ℝ ((T.symm ∘ g) '' s) := by
  have := Submodule.mem_map_of_mem (f := T.symm.toLinearEquiv.toLinearMap) h
  rwa [Submodule.map_span, ← Set.image_comp] at this

lemma sub_gramSchmidt_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (f : Fin n → E) (i : Fin n) : f i - gramSchmidt ℝ f i ∈ Submodule.span ℝ (f '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio ℝ f i, gramSchmidt_def' ℝ f i, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [Submodule.starProjection_singleton]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)

lemma gramSchmidt_mem_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (f : Fin n → E) (i : Fin n) : gramSchmidt ℝ f i ∈ Submodule.span ℝ (Set.range f) :=
  Submodule.span_mono (Set.image_subset_range _ _) (gramSchmidt_mem_span ℝ f le_rfl)

/-! ### The leaves of `ffLDL` and the Gram–Schmidt norms of `M_{2^k/1}(B)` -/

/-- The leaves `D_1, …, D_{2n}` of the tree, from left to right. -/
def leaves : (k : ℕ) → FFTree k → Fin (2 ^ (k + 1)) → ℝ
  | 0, .leaf _ d0 d1, col => ![Qd.toR d0, Qd.toR d1] ((pc 0).symm col).1
  | k + 1, .node _ T0 T1, col =>
    leaves k (![T0, T1] ((pc (k + 1)).symm col).1) ((pc (k + 1)).symm col).2

lemma leaves_leaf (l d0 d1 : Qd 0) (c : Fin 2) (e : Fin (2 ^ 0)) :
    leaves 0 (.leaf l d0 d1) (pc 0 (c, e)) = ![Qd.toR d0, Qd.toR d1] c := by
  simp [leaves]

lemma leaves_node (L : Qd (k + 1)) (T0 T1 : FFTree k) (c : Fin 2) (e : Fin (2 ^ (k + 1))) :
    leaves (k + 1) (.node L T0 T1) (pc (k + 1) (c, e)) = leaves k (![T0, T1] c) e := by
  simp [leaves]

/-- The columns of the paper's `B̃_n` (`n = 2^k`), defined along the tree: at the bottom level
`(b₀, b₁ - L b₀)`, and at level `k + 1` the columns of `B̃` for `M(b̃₀)` and for `M(b̃₁)`, with
`(b̃₀, b̃₁) = (b₀, b₁ - L b₀)` (carried back to `ℝ^{ι × 2^{k+1}}` by `Tr⁻¹`). -/
def gsCols : (k : ℕ) → {ι : Type} → [Fintype ι] → (ι → Qd k) × (ι → Qd k) →
    Fin (2 ^ (k + 1)) → EuclideanSpace ℝ (ι × Fin (2 ^ k))
  | 0, _, _, B, col => ![rv B.1, rv (gs1 B)] ((pc 0).symm col).1
  | k + 1, ι, _, B, col => (Tr ι k).symm
      (gsCols k (![Mcol B.1, Mcol (gs1 B)] ((pc (k + 1)).symm col).1) ((pc (k + 1)).symm col).2)

/-- **`M_{2^k/1}(B) = B̃_n L_n` and `B̃_n† B̃_n = Diag(D_1, …, D_{2n})`** (the paper's remark after
Algorithm 2, by induction along the tree): the columns `b̃_i` of `B̃_n` (`gsCols`) are orthogonal,
`‖b̃_i‖₂² = D_i` for the leaves `D_i` of `ffLDL(B†B)`, and `b_i - b̃_i ∈ span(b_j : j < i)` for
the columns `b_i` of `M_{2^k/1}(B)`; the last property is the factorisation
`M_{2^k/1}(B) = B̃_n L_n` with `L_n` unit upper triangular. -/
theorem gsCols_spec : ∀ (k : ℕ) {ι : Type} [Fintype ι] (B : (ι → Qd k) × (ι → Qd k)), PosDefB B →
    (∀ i j, i ≠ j → inner ℝ (gsCols k B i) (gsCols k B j) = 0) ∧
      (∀ col, ‖gsCols k B col‖ ^ 2 = leaves k (ffLDL k (gram B)) col) ∧
      ∀ col, MBcol B col - gsCols k B col ∈ Submodule.span ℝ (MBcol B '' Set.Iio col)
  | 0, ι, _, B, hB => by
    have hu := posDef_isUnit hB
    have hf : ∀ c e, MBcol B (pc 0 (c, e)) = rv (![B.1, B.2] c) := fun c e => by
      rw [MBcol_pc]; congr 1; funext r; rw [show β 0 e = 1 from rfl, mul_one]
    have hu' : ∀ c e, gsCols 0 B (pc 0 (c, e)) = ![rv B.1, rv (gs1 B)] c := fun c e => by
      simp [gsCols]
    have horth : inner ℝ (rv B.1) (rv (gs1 B)) = 0 := inner_rv_orth' _ _ (gs_orth B hu)
    refine ⟨fun i j hij => ?_, fun col => ?_, fun i => ?_⟩
    · obtain ⟨⟨c, e⟩, rfl⟩ := (pc 0).surjective i
      obtain ⟨⟨c', e'⟩, rfl⟩ := (pc 0).surjective j
      have hc : c ≠ c' := fun h => hij (by rw [h, Subsingleton.elim e e'])
      rw [hu', hu']
      fin_cases c <;> fin_cases c' <;> simp_all [real_inner_comm]
    · obtain ⟨⟨c, e⟩, rfl⟩ := (pc 0).surjective col
      rw [hu', ffLDL, leaves_leaf]
      fin_cases c
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        rw [norm_rv_sq, ← toR_gram_self]; rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [norm_rv_sq, ← toR_gram_self, gram_gs1 B hu]
    · obtain ⟨⟨c, e⟩, rfl⟩ := (pc 0).surjective i
      rw [hu', hf]
      fin_cases c
      · simp
      · have h : rv (![B.1, B.2] 1) - ![rv B.1, rv (gs1 B)] 1 =
            Qd.toR (ldlL (gram B)) • rv B.1 := by
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [← rv_sub, ← rv_ofR]
          congr 1; funext r; simp only [Pi.sub_apply, gs1, sub_sub_cancel]; rfl
        simp only [Fin.mk_one, Fin.isValue]
        rw [h]
        refine Submodule.smul_mem _ _
          (Submodule.subset_span ⟨pc 0 (0, e), pc_zero_lt_one e e, ?_⟩)
        rw [hf]; rfl
  | k + 1, ι, _, B, hB => by
    have hu := posDef_isUnit hB
    have h0 : fftM (gram B 0 0) = gram (Mcol B.1) := by rw [gram_Mcol, gram_00]
    have h1 : fftM (ldlD1 (gram B)) = gram (Mcol (gs1 B)) := by rw [gram_Mcol, gram_gs1 B hu]
    -- the induction hypothesis for `M(b̃₀)` and `M(b̃₁)`
    have ih : ∀ c, PosDefB (![Mcol B.1, Mcol (gs1 B)] c) := fun c => by
      fin_cases c
      · exact posDef_Mcol_fst hB
      · exact posDef_Mcol_gs1 hB
    set T := Tr ι k
    set f := MBcol B
    have hf : ∀ c e, f (pc (k + 1) (c, e)) = rv fun r => ![B.1, B.2] c r * β (k + 1) e :=
      fun c e => MBcol_pc B c e
    -- the columns of `M(b̃₀)` and `M(b̃₁)`
    have hc0 : ∀ e, T.symm (MBcol (Mcol B.1) e) = f (pc (k + 1) (0, e)) := fun e => by
      rw [← Tr_col, LinearIsometryEquiv.symm_apply_apply, hf]; rfl
    have hc1 : ∀ e, T.symm (MBcol (Mcol (gs1 B)) e) = rv fun r => gs1 B r * β (k + 1) e :=
      fun e => by rw [← Tr_col, LinearIsometryEquiv.symm_apply_apply]
    -- `rv(b₀ y)` lies in the span of the first half of the columns
    have hfst : ∀ (e : Fin (2 ^ (k + 1))) (y : Qd (k + 1)),
        (rv fun r => B.1 r * y) ∈ Submodule.span ℝ (f '' Set.Iio (pc (k + 1) (1, e))) := by
      intro e y
      refine Submodule.span_mono ?_ (rv_mul_mem_span B.1 y)
      rintro _ ⟨e'', rfl⟩
      exact ⟨pc (k + 1) (0, e''), pc_zero_lt_one e'' e, by rw [hf]; rfl⟩
    have hcorr : ∀ e, f (pc (k + 1) (1, e)) - (rv fun r => gs1 B r * β (k + 1) e) =
        rv fun r => B.1 r * (ldlL (gram B) * β (k + 1) e) := fun e => by
      rw [hf, ← rv_sub]; congr 1; funext r
      simp only [Pi.sub_apply, gs1, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    set G : Fin 2 → Fin (2 ^ (k + 1)) → EuclideanSpace ℝ ((ι × Fin 2) × Fin (2 ^ k)) :=
      fun c => gsCols k (![Mcol B.1, Mcol (gs1 B)] c)
    have hu' : ∀ c e, gsCols (k + 1) B (pc (k + 1) (c, e)) = T.symm (G c e) := fun c e => by
      simp [gsCols, G, T]
    -- `G c e` lies in the span of the columns of `M(b̃_c)`
    have hGmem : ∀ c e, G c e ∈
        Submodule.span ℝ (Set.range (MBcol (![Mcol B.1, Mcol (gs1 B)] c))) := fun c e => by
      have h := (gsCols_spec k _ (ih c)).2.2 e
      have : G c e = MBcol (![Mcol B.1, Mcol (gs1 B)] c) e -
          (MBcol (![Mcol B.1, Mcol (gs1 B)] c) e - G c e) := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨e, rfl⟩)
        (Submodule.span_mono (Set.image_subset_range _ _) h)
    -- `T⁻¹(G c e)` lies in the span of the `rv(b̃_c β_e)`
    have hG0 : ∀ e, T.symm (G 0 e) ∈
        Submodule.span ℝ (Set.range fun e => rv fun r => B.1 r * β (k + 1) e) := fun e => by
      have := symm_mem_span T _ Set.univ (by rw [Set.image_univ]; exact hGmem 0 e)
      rw [Set.image_univ] at this
      convert this using 3
      funext e'; simp only [Function.comp_apply, Matrix.cons_val_zero, hc0, hf]
    have hG1 : ∀ e, T.symm (G 1 e) ∈
        Submodule.span ℝ (Set.range fun e => rv fun r => gs1 B r * β (k + 1) e) := fun e => by
      have := symm_mem_span T _ Set.univ (by rw [Set.image_univ]; exact hGmem 1 e)
      rw [Set.image_univ] at this
      convert this using 3
      funext e'; simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hc1]
    have hperp : Submodule.span ℝ (Set.range fun e => rv fun r => B.1 r * β (k + 1) e) ⟂
        Submodule.span ℝ (Set.range fun e => rv fun r => gs1 B r * β (k + 1) e) := by
      rw [Submodule.isOrtho_span]
      rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
      exact inner_rv_orth _ _ (gs_orth B hu) _ _
    refine ⟨fun i j hij => ?_, fun col => ?_, fun i => ?_⟩
    · -- orthogonality: inside a block by the induction hypothesis, across blocks by `hperp`
      obtain ⟨⟨c, e⟩, rfl⟩ := (pc (k + 1)).surjective i
      obtain ⟨⟨c', e'⟩, rfl⟩ := (pc (k + 1)).surjective j
      rw [hu', hu']
      by_cases hc : c = c'
      · subst hc
        have he : e ≠ e' := fun h => hij (by rw [h])
        rw [LinearIsometryEquiv.inner_map_map]
        exact (gsCols_spec k _ (ih c)).1 e e' he
      · fin_cases c <;> fin_cases c'
        · exact absurd rfl hc
        · exact hperp.inner_eq (hG0 e) (hG1 e')
        · rw [real_inner_comm]; exact hperp.inner_eq (hG0 e') (hG1 e)
        · exact absurd rfl hc
    · -- the squared norms are the leaves, by the induction hypothesis
      obtain ⟨⟨c, e⟩, rfl⟩ := (pc (k + 1)).surjective col
      rw [hu', LinearIsometryEquiv.norm_map, ffLDL, h0, h1, leaves_node]
      fin_cases c
      · exact (gsCols_spec k _ (ih 0)).2.1 e
      · exact (gsCols_spec k _ (ih 1)).2.1 e
    · -- the factorisation, from those of `M(b̃₀)` and `M(b̃₁)`
      obtain ⟨⟨c, e⟩, rfl⟩ := (pc (k + 1)).surjective i
      rw [hu']
      fin_cases c
      · -- `b₀`-columns: the factorisation of `M(b̃₀)`
        have h := symm_mem_span T _ _ ((gsCols_spec k _ (ih 0)).2.2 e)
        rw [map_sub] at h
        simp only [Matrix.cons_val_zero] at h
        rw [hc0] at h
        refine Submodule.span_mono ?_ h
        rintro _ ⟨e', he', rfl⟩
        exact ⟨pc (k + 1) (0, e'), (pc_lt_pc_same 0 e' e).2 he', by
          simp only [Function.comp_apply, hc0]⟩
      · -- `b₁`-columns: the correction `L b₀` and the factorisation of `M(b̃₁)`
        have h := symm_mem_span T _ _ ((gsCols_spec k _ (ih 1)).2.2 e)
        rw [map_sub] at h
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
        rw [hc1] at h
        have e2 : f (pc (k + 1) (1, e)) - T.symm (G 1 e) =
            (f (pc (k + 1) (1, e)) - rv fun r => gs1 B r * β (k + 1) e) +
              ((rv fun r => gs1 B r * β (k + 1) e) - T.symm (G 1 e)) := by abel
        simp only [Fin.mk_one, Fin.isValue]
        rw [e2, hcorr]
        refine Submodule.add_mem _ (hfst e _) ?_
        refine (Submodule.span_le.2 ?_) h
        rintro _ ⟨e', he', rfl⟩
        simp only [Function.comp_apply, hc1, SetLike.mem_coe]
        have h3 : (rv fun r => gs1 B r * β (k + 1) e') = f (pc (k + 1) (1, e')) -
            rv fun r => B.1 r * (ldlL (gram B) * β (k + 1) e') := by rw [← hcorr, sub_sub_cancel]
        rw [h3]
        refine Submodule.sub_mem _ (Submodule.subset_span ⟨pc (k + 1) (1, e'),
          (pc_lt_pc_same 1 e' e).2 he', rfl⟩) ?_
        exact Submodule.span_mono (Set.image_mono fun x hx =>
          lt_trans (Set.mem_Iio.1 hx) ((pc_lt_pc_same 1 e' e).2 he')) (hfst e' _)

/-- `B̃_n` is the Gram–Schmidt matrix of `M_{2^k/1}(B)`: by `gsCols_spec`, its columns are
orthogonal and `M_{2^k/1}(B) = B̃_n L_n` with `L_n` unit upper triangular, and these properties
determine the Gram–Schmidt vectors (`gramSchmidt_eq_of`). -/
theorem gramSchmidt_MBcol {k : ℕ} (B : (ι → Qd k) × (ι → Qd k)) (hB : PosDefB B)
    (col : Fin (2 ^ (k + 1))) : gramSchmidt ℝ (MBcol B) col = gsCols k B col :=
  gramSchmidt_eq_of _ _ (gsCols_spec k B hB).1 (gsCols_spec k B hB).2.2 col

/-- **The leaves of `ffLDL(B†B)` are the squared Gram–Schmidt norms of `M_{2^k/1}(B)`**
(the paper's remark after Algorithm 2): `Diag(D_1, …, D_{2n}) = B̃_n† B̃_n`, so `‖b̃_i‖₂² = D_i`. -/
theorem gs_leaves (k : ℕ) {ι : Type} [Fintype ι] (B : (ι → Qd k) × (ι → Qd k))
    (hB : PosDefB B) (col : Fin (2 ^ (k + 1))) :
    ‖gramSchmidt ℝ (MBcol B) col‖ ^ 2 = leaves k (ffLDL k (gram B)) col := by
  rw [gramSchmidt_MBcol B hB]
  exact (gsCols_spec k B hB).2.1 col

/-- The Gram–Schmidt norm `‖M_{2^k/1}(B)‖_GS = max_i ‖b̃_i‖₂` of the columns of `M_{2^k/1}(B)`. -/
def gsNormM (B : (ι → Qd k) × (ι → Qd k)) : ℝ := ⨆ col, ‖gramSchmidt ℝ (MBcol B) col‖

/-- `√D_i ≤ ‖B‖_GS` for every leaf `D_i` of `ffLDL(B†B)`. -/
theorem sqrt_leaves_le (B : (ι → Qd k) × (ι → Qd k)) (hB : PosDefB B) (col : Fin (2 ^ (k + 1))) :
    √(leaves k (ffLDL k (gram B)) col) ≤ gsNormM B := by
  rw [← gs_leaves k B hB col, Real.sqrt_sq (norm_nonneg _)]
  exact le_ciSup (f := fun col => ‖gramSchmidt ℝ (MBcol B) col‖) (Set.finite_range _).bddAbove col

/-- The leaves of `ffLDL(B†B)` are positive. -/
theorem leaves_pos : ∀ (k : ℕ) (G : Matrix (Fin 2) (Fin 2) (Qd k)), LDLOk k G →
    ∀ col, 0 < leaves k (ffLDL k G) col
  | 0, G, h, col => by
    obtain ⟨⟨c, e⟩, rfl⟩ := (pc 0).surjective col
    rw [ffLDL, leaves_leaf]
    fin_cases c
    · exact h.1
    · exact h.2
  | k + 1, G, h, col => by
    obtain ⟨⟨c, e⟩, rfl⟩ := (pc (k + 1)).surjective col
    rw [ffLDL, leaves_node]
    fin_cases c
    · exact leaves_pos k _ h.2.1 e
    · exact leaves_pos k _ h.2.2 e

/-! ### The order of the columns inside each block -/

section BlockOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖b̃_i‖₂ ≤ ‖b_i - w‖₂` for every `w` in the span of the earlier vectors. -/
lemma norm_gramSchmidt_le {n : ℕ} (f : Fin n → E) (i : Fin n) {w : E}
    (hw : w ∈ Submodule.span ℝ (f '' Set.Iio i)) : ‖gramSchmidt ℝ f i‖ ≤ ‖f i - w‖ := by
  set K := Submodule.span ℝ (f '' Set.Iio i)
  have hv : f i - gramSchmidt ℝ f i - w ∈ K := K.sub_mem (sub_gramSchmidt_mem f i) hw
  have hK : K = Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio i) := (span_gramSchmidt_Iio ℝ f i).symm
  have horth : inner ℝ (gramSchmidt ℝ f i) (f i - gramSchmidt ℝ f i - w) = 0 := by
    rw [hK] at hv
    refine Submodule.span_induction (p := fun x _ => inner ℝ (gramSchmidt ℝ f i) x = 0) ?_
      (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
      (fun a x _ hx => by rw [inner_smul_right, hx, mul_zero]) hv
    rintro _ ⟨j, hj, rfl⟩
    exact gramSchmidt_orthogonal ℝ f (ne_of_lt hj).symm
  have e : f i - w = gramSchmidt ℝ f i + (f i - gramSchmidt ℝ f i - w) := by abel
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [e]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [sq, sq, h2]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

variable {k : ℕ}

lemma lt_pc_zero_iff (i : Fin (2 ^ (k + 1))) (c : Fin 2) :
    i < pc k (c, 0) ↔ ((pc k).symm i).1 < c := by
  obtain ⟨⟨c', e'⟩, rfl⟩ := (pc k).surjective i
  rw [Equiv.symm_apply_apply, Fin.lt_def, pc_val, pc_val, Fin.lt_def]
  have := e'.isLt
  simp only [Fin.val_zero]
  constructor
  · intro h; by_contra h'
    have h' := not_lt.1 h'
    have : 2 ^ k * (c : ℕ) ≤ 2 ^ k * (c' : ℕ) := Nat.mul_le_mul_left _ h'
    omega
  · intro h
    have : 2 ^ k * ((c' : ℕ) + 1) ≤ 2 ^ k * (c : ℕ) := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at this
    omega

lemma pc_zero_le (c : Fin 2) (e : Fin (2 ^ k)) : pc k (c, 0) ≤ pc k (c, e) := by
  rw [Fin.le_def, pc_val, pc_val]; simp

lemma lt_pc_of_fst_lt (i : Fin (2 ^ (k + 1))) (c : Fin 2) (e : Fin (2 ^ k))
    (h : ((pc k).symm i).1 < c) : i < pc k (c, e) := by
  exact lt_of_lt_of_le ((lt_pc_zero_iff i c).2 h) (pc_zero_le c e)

/-- A permutation of the columns inside each block. -/
def blockPerm (τ : Equiv.Perm (Fin (2 ^ k))) : Equiv.Perm (Fin (2 ^ (k + 1))) :=
  (pc k).symm.trans (((Equiv.refl (Fin 2)).prodCongr τ).trans (pc k))

lemma blockPerm_pc (τ : Equiv.Perm (Fin (2 ^ k))) (c : Fin 2) (e : Fin (2 ^ k)) :
    blockPerm τ (pc k (c, e)) = pc k (c, τ e) := by
  simp [blockPerm]

lemma fst_blockPerm (τ : Equiv.Perm (Fin (2 ^ k))) (i : Fin (2 ^ (k + 1))) :
    ((pc k).symm (blockPerm τ i)).1 = ((pc k).symm i).1 := by
  obtain ⟨⟨c, e⟩, rfl⟩ := (pc k).surjective i
  rw [blockPerm_pc]; simp


/-- **The maximum Gram–Schmidt norm does not depend on the order of the columns inside each
block.** Let `f(c, j)` (`c ∈ {0, 1}`, `j < N = 2^k`) be columns with a linear isometry `X` that acts
as a negacyclic shift on each block: `X f(c, j) = f(c, j+1)` for `j + 1 < N` and
`X f(c, N-1) = -f(c, 0)`. Then for every permutation `τ` of the columns inside each block,
`max_i ‖g̃_i‖₂ = max_i ‖f̃_i‖₂` for `g(c, e) = f(c, τ(e))`. The span `W_c` of the earlier blocks is
invariant under `X`, which preserves the ℓ₂ norm, so every Gram–Schmidt vector of block `c` has
norm at most `dist(f(c, 0), W_c)`, and the first column of the block attains it. -/
theorem iSup_gramSchmidt_blockPerm (f : Fin (2 ^ (k + 1)) → E) (X : E →ₗᵢ[ℝ] E)
    (hX1 : ∀ c (j : Fin (2 ^ k)) (h : (j : ℕ) + 1 < 2 ^ k),
      X (f (pc k (c, j))) = f (pc k (c, ⟨j + 1, h⟩)))
    (hX2 : ∀ c, X (f (pc k (c, ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) one_pos⟩))) =
      -f (pc k (c, 0)))
    (τ : Equiv.Perm (Fin (2 ^ k))) :
    ⨆ i, ‖gramSchmidt ℝ (f ∘ blockPerm τ) i‖ = ⨆ i, ‖gramSchmidt ℝ f i‖ := by
  set T : E →ₗ[ℝ] E := X.toLinearMap
  have hT : ∀ v, T v = X v := fun v => rfl
  -- the span of the blocks before block `c`
  set W : Fin 2 → Submodule ℝ E := fun c =>
    Submodule.span ℝ (f '' {i | ((pc k).symm i).1 < c})
  -- `T^m` preserves the ℓ₂ norm and every `W c`
  have hnorm : ∀ m v, ‖(T ^ m) v‖ = ‖v‖ := fun m => by
    induction m with
    | zero => intro v; rfl
    | succ m ih => intro v; rw [pow_succ', Module.End.mul_apply, hT, X.norm_map, ih]
  have hWX : ∀ c, ∀ v ∈ W c, T v ∈ W c := fun c v hv => by
    have : Submodule.map T (W c) ≤ W c := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      obtain ⟨⟨c', j⟩, rfl⟩ := (pc k).surjective i
      simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hi
      rw [hT]
      by_cases hj : (j : ℕ) + 1 < 2 ^ k
      · rw [hX1 c' j hj]
        exact Submodule.subset_span ⟨_, by simpa using hi, rfl⟩
      · have : j = ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) one_pos⟩ := by
          ext; simp only; omega
        rw [this, hX2 c']
        exact (W c).neg_mem (Submodule.subset_span ⟨_, by simpa using hi, rfl⟩)
    exact this ⟨v, hv, rfl⟩
  have hWT : ∀ c m, ∀ v ∈ W c, (T ^ m) v ∈ W c := fun c m => by
    induction m with
    | zero => intro v hv; exact hv
    | succ m ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hWX c _ (ih v hv)
  -- `T^r f(c, j) = f(c, j + r)` and `T^(2 ^ k - m) f(c, m) = -f(c, 0)`
  have hshift : ∀ c r (j : Fin (2 ^ k)) (h : (j : ℕ) + r < 2 ^ k),
      (T ^ r) (f (pc k (c, j))) = f (pc k (c, ⟨j + r, h⟩)) := fun c r => by
    induction r with
    | zero => intro j h; rfl
    | succ r ih =>
      intro j h
      rw [pow_succ', Module.End.mul_apply, ih j (by omega), hT,
        hX1 c _ (by change (j : ℕ) + r + 1 < 2 ^ k; omega)]
      rfl
  have hback : ∀ c (m : Fin (2 ^ k)),
      (T ^ (2 ^ k - (m : ℕ))) (f (pc k (c, m))) = -f (pc k (c, 0)) := by
    intro c m
    have hm := m.isLt
    have e : 2 ^ k - (m : ℕ) = (2 ^ k - 1 - m) + 1 := by omega
    rw [e, pow_succ', Module.End.mul_apply, hshift c _ m (by omega), hT]
    have h' : (⟨(m : ℕ) + (2 ^ k - 1 - m), by omega⟩ : Fin (2 ^ k)) =
        ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) one_pos⟩ :=
      Fin.ext (show (m : ℕ) + (2 ^ k - 1 - m) = 2 ^ k - 1 by omega)
    rw [h', hX2 c]
  -- `D c = ‖f̃(c, 0)‖₂ = dist(f(c, 0), W c)`
  set D : Fin 2 → ℝ := fun c => ‖gramSchmidt ℝ f (pc k (c, 0))‖
  have hspan : ∀ (g : Fin (2 ^ (k + 1)) → E) (π : Equiv.Perm (Fin (2 ^ (k + 1)))),
      (∀ i, ((pc k).symm (π i)).1 = ((pc k).symm i).1) → g = f ∘ π → ∀ c,
      Submodule.span ℝ (g '' Set.Iio (pc k (c, 0))) = W c := by
    intro g π hπ hg c
    congr 1
    ext v
    simp only [hg, Set.mem_image, Set.mem_Iio, Function.comp_apply, Set.mem_ofPred_eq,
      lt_pc_zero_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨π i, by rw [hπ]; exact hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨π.symm i, by rw [← hπ, Equiv.apply_symm_apply]; exact hi, by
        rw [Equiv.apply_symm_apply]⟩
  have hWle : ∀ (g : Fin (2 ^ (k + 1)) → E) (π : Equiv.Perm (Fin (2 ^ (k + 1)))),
      (∀ i, ((pc k).symm (π i)).1 = ((pc k).symm i).1) → g = f ∘ π → ∀ c e,
      W c ≤ Submodule.span ℝ (g '' Set.Iio (pc k (c, e))) := by
    intro g π hπ hg c e
    rw [← hspan g π hπ hg c]
    exact Submodule.span_mono (Set.image_mono fun i hi => lt_of_lt_of_le hi (pc_zero_le c e))
  -- every Gram–Schmidt vector of `g = f ∘ π` in block `c` has norm at most `D c`, and the first
  -- one has norm `D c`
  have key : ∀ (π : Equiv.Perm (Fin (2 ^ (k + 1)))),
      (∀ i, ((pc k).symm (π i)).1 = ((pc k).symm i).1) →
      (∀ i, ‖gramSchmidt ℝ (f ∘ π) i‖ ≤ D ((pc k).symm i).1) ∧
        ∀ c, ‖gramSchmidt ℝ (f ∘ π) (pc k (c, 0))‖ = D c := by
    intro π hπ
    have hpW : ∀ c, f (pc k (c, 0)) - gramSchmidt ℝ f (pc k (c, 0)) ∈ W c := fun c => by
      rw [← hspan f (Equiv.refl _) (fun _ => rfl) rfl c]; exact sub_gramSchmidt_mem f _
    have hπc : ∀ c e, π (pc k (c, e)) = pc k (c, ((pc k).symm (π (pc k (c, e)))).2) := by
      intro c e
      have := hπ (pc k (c, e))
      rw [Equiv.symm_apply_apply] at this
      conv_lhs => rw [← Equiv.apply_symm_apply (pc k) (π (pc k (c, e)))]
      rw [show (pc k).symm (π (pc k (c, e))) = (c, ((pc k).symm (π (pc k (c, e)))).2) from
        Prod.ext this rfl]
    have hle : ∀ i, ‖gramSchmidt ℝ (f ∘ π) i‖ ≤ D ((pc k).symm i).1 := by
      intro i
      obtain ⟨⟨c, e⟩, rfl⟩ := (pc k).surjective i
      rw [Equiv.symm_apply_apply]
      set m := ((pc k).symm (π (pc k (c, e)))).2
      set p := f (pc k (c, 0)) - gramSchmidt ℝ f (pc k (c, 0))
      have h1 := norm_gramSchmidt_le (f ∘ π) (pc k (c, e))
        (hWle _ π hπ rfl c e (hWT c m p (hpW c)))
      refine h1.trans (le_of_eq ?_)
      have hfm : (f ∘ π) (pc k (c, e)) = (T ^ (m : ℕ)) (f (pc k (c, 0))) := by
        rw [Function.comp_apply, hπc, hshift c m 0 (by rw [Fin.val_zero, zero_add]; exact m.isLt)]
        congr 3; exact Fin.ext (by simp [m])
      rw [hfm, ← map_sub, hnorm]
      simp only [p, sub_sub_cancel, D]
    refine ⟨hle, fun c => le_antisymm (by simpa using hle (pc k (c, 0))) ?_⟩
    -- `D c ≤ ‖g̃(c, 0)‖₂`, with `S = -T^(2 ^ k - m)` sending `g(c, 0) = f(c, m)` to `f(c, 0)`
    set m := ((pc k).symm (π (pc k (c, 0)))).2
    set p := (f ∘ π) (pc k (c, 0)) - gramSchmidt ℝ (f ∘ π) (pc k (c, 0))
    have hp : p ∈ W c := by
      rw [← hspan (f ∘ π) π hπ rfl c]; exact sub_gramSchmidt_mem _ _
    have hSp : -(T ^ (2 ^ k - (m : ℕ))) p ∈ Submodule.span ℝ (f '' Set.Iio (pc k (c, 0))) := by
      rw [hspan f (Equiv.refl _) (fun _ => rfl) rfl c]
      exact (W c).neg_mem (hWT c _ p hp)
    have h1 := norm_gramSchmidt_le f (pc k (c, 0)) hSp
    refine h1.trans (le_of_eq ?_)
    have hf0 : f (pc k (c, 0)) = -(T ^ (2 ^ k - (m : ℕ))) ((f ∘ π) (pc k (c, 0))) := by
      rw [Function.comp_apply, hπc, hback, neg_neg]
    rw [hf0, ← neg_sub', norm_neg, ← map_sub, hnorm]
    simp only [p, sub_sub_cancel]
  -- both suprema are `max_c D c`
  have hsup : ∀ (π : Equiv.Perm (Fin (2 ^ (k + 1)))),
      (∀ i, ((pc k).symm (π i)).1 = ((pc k).symm i).1) →
      ⨆ i, ‖gramSchmidt ℝ (f ∘ π) i‖ = ⨆ c, D c := by
    intro π hπ
    obtain ⟨h1, h2⟩ := key π hπ
    have hb : BddAbove (Set.range D) := (Set.finite_range _).bddAbove
    have hb' : BddAbove (Set.range fun i => ‖gramSchmidt ℝ (f ∘ π) i‖) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm (ciSup_le fun i => (h1 i).trans (le_ciSup hb _)) (ciSup_le fun c => ?_)
    rw [← h2 c]
    exact le_ciSup hb' _
  rw [hsup (blockPerm τ) (fst_blockPerm τ), ← hsup (Equiv.refl _) (fun _ => rfl)]
  rfl

end BlockOrder


/-! ### `V_{2^k/1}` is the coefficient vector up to the bit-reversal permutation -/

section BitRev

/-- **The bit-reversal permutation** `σ_k` of `Fin (2^k)`: `σ_0 = id` and
`σ_{k+1}(b · 2^k + i) = 2 σ_k(i) + b`. -/
def bitRev : (k : ℕ) → Fin (2 ^ k) ≃ Fin (2 ^ k)
  | 0 => Equiv.refl _
  | k + 1 => (pc k).symm.trans
      ((Equiv.prodComm _ _).trans (((bitRev k).prodCongr (Equiv.refl _)).trans (pe k)))

lemma bitRev_pc (k : ℕ) (b : Fin 2) (i : Fin (2 ^ k)) :
    bitRev (k + 1) (pc k (b, i)) = pe k (bitRev k i, b) := by
  simp [bitRev]

/-- **`V_{2^k/1}(a)_j = a_{σ_k(j)}`**: the vector `V_{2^k/1}(a)` is the coefficient vector of `a`
(natural order `1, X, …, X^{2^k-1}`, `Qd.coefR`) permuted by the bit reversal `σ_k`. -/
theorem vR_eq_coefR : ∀ (k : ℕ) (a : Qd k) (j : Fin (2 ^ k)),
    vR k a j = Qd.coefR k a (bitRev k j)
  | 0, _, _ => rfl
  | k + 1, a, j => by
    obtain ⟨⟨b, i⟩, rfl⟩ := (pc k).surjective j
    rw [vR_pc, bitRev_pc, Qd.coefR_succ, vR_eq_coefR k]

lemma coefR_β (k : ℕ) (e : Fin (2 ^ k)) : Qd.coefR k (β k e) = Pi.single (bitRev k e) 1 := by
  funext x
  obtain ⟨j, rfl⟩ := (bitRev k).surjective x
  rw [← vR_eq_coefR, vR_β]
  simp only [Pi.single_apply, (bitRev k).injective.eq_iff]

lemma Qd.toPoly_gen (k : ℕ) : Qd.toPoly k (Qd.gen k) = AdjoinRoot.root _ :=
  towEquiv_gen QTower k

/-- `β_e = X^{σ_k(e)}`. -/
theorem β_eq_gen_pow (k : ℕ) (e : Fin (2 ^ k)) : β k e = Qd.gen k ^ (bitRev k e : ℕ) := by
  have h : ∀ x : Qd k, Qd.coefR k x = (coeffBasis (2 ^ k) ℝ).equivFun (Qd.toPoly k x) :=
    fun x => (towEquiv_coeff QTower k x).symm
  apply (Qd.toPoly k).injective
  apply (coeffBasis (2 ^ k) ℝ).equivFun.injective
  rw [map_pow, Qd.toPoly_gen, ← coeffBasis_apply_pow, ← h, coefR_β]
  funext j
  rw [Module.Basis.equivFun_self, Pi.single_apply]
  simp only [eq_comm]

/-- `X^{2^k} = -1` in `Q(k)`. -/
lemma Qd.gen_pow_two_pow (k : ℕ) : Qd.gen k ^ 2 ^ k = -1 := by
  apply (Qd.toPoly k).injective
  rw [map_pow, Qd.toPoly_gen, map_neg, map_one]
  exact root_pow_self (2 ^ k)

end BitRev

/-! ### The columns of `M_{2^k/1}(B)` in the natural order -/

section Natural

variable {k : ℕ} {ι : Type} [Fintype ι]

/-- The coefficient vector of `x ∈ Q(k)^ι` in `ℝ^{ι × 2^k}` (natural order in each entry). -/
def cvec (x : ι → Qd k) : EuclideanSpace ℝ (ι × Fin (2 ^ k)) :=
  WithLp.toLp 2 fun ri => Qd.coefR k (x ri.1) ri.2

/-- The row permutation `(r, j) ↦ (r, σ_k(j))`, an isometry of `ℝ^{ι × 2^k}`. -/
def rowPerm (ι : Type) [Fintype ι] (k : ℕ) :
    EuclideanSpace ℝ (ι × Fin (2 ^ k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin (2 ^ k)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.refl ι).prodCongr (bitRev k).symm)

/-- `rv x` is the coefficient vector of `x` with the rows permuted by `σ_k`. -/
lemma rv_eq_rowPerm (x : ι → Qd k) : rv x = rowPerm ι k (cvec x) := by
  apply (WithLp.equiv 2 _).injective
  funext ri
  obtain ⟨r, j⟩ := ri
  simp [rv, cvec, rowPerm, LinearIsometryEquiv.piLpCongrLeft_apply, vR_eq_coefR]

/-- The columns of `M_{2^k/1}(B)` in the natural order of Definition 7: column `(c, j)` is the
coefficient vector of `X^j b_c`. -/
def natCol (B : (ι → Qd k) × (ι → Qd k)) (col : Fin (2 ^ (k + 1))) :
    EuclideanSpace ℝ (ι × Fin (2 ^ k)) :=
  cvec fun r => ![B.1, B.2] ((pc k).symm col).1 r * Qd.gen k ^ (((pc k).symm col).2 : ℕ)

/-- **Column `(c, e)` of `M_{2^k/1}(B)` is the coefficient vector of `X^{σ_k(e)} b_c`**, with the
rows permuted by `σ_k`. -/
theorem MBcol_eq_natCol (B : (ι → Qd k) × (ι → Qd k)) :
    MBcol B = rowPerm ι k ∘ natCol B ∘ blockPerm (bitRev k) := by
  funext col
  obtain ⟨⟨c, e⟩, rfl⟩ := (pc k).surjective col
  simp only [Function.comp_apply, blockPerm_pc, natCol, Equiv.symm_apply_apply, MBcol_pc,
    β_eq_gen_pow, ← rv_eq_rowPerm]

/-- The Gram–Schmidt vectors of `T ∘ f` are `T` applied to those of `f`, for a linear isometry
`T`. -/
lemma gramSchmidt_map {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (T : E ≃ₗᵢ[ℝ] F) {n : ℕ} (f : Fin n → E)
    (i : Fin n) : gramSchmidt ℝ (T ∘ f) i = T (gramSchmidt ℝ f i) := by
  refine gramSchmidt_eq_of (T ∘ f) (fun i => T (gramSchmidt ℝ f i)) (fun i j hij => ?_)
    (fun i => ?_) i
  · rw [LinearIsometryEquiv.inner_map_map]; exact gramSchmidt_orthogonal ℝ f hij
  · have := Submodule.mem_map_of_mem (f := T.toLinearEquiv.toLinearMap) (sub_gramSchmidt_mem f i)
    rw [Submodule.map_span, ← Set.image_comp] at this
    simpa [map_sub] using this

lemma vR_finset_sum {α : Type*} (s : Finset α) (g : α → Qd k) :
    vR k (∑ a ∈ s, g a) = ∑ a ∈ s, vR k (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vR_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vR_add, ih]

omit [Fintype ι] in
/-- Every vector of `ℝ^{ι × 2^k}` is `rv x` for some `x ∈ Q(k)^ι`. -/
lemma rv_surjective : Function.Surjective (rv : (ι → Qd k) → _) := fun v => by
  refine ⟨fun r => ∑ e, ofR k (v (r, e)) * β k e, ?_⟩
  apply (WithLp.equiv 2 _).injective
  funext ri
  obtain ⟨r, i⟩ := ri
  simp only [rv, WithLp.equiv_apply, vR_finset_sum, vR_ofR_mul, vR_β]
  simp [Finset.sum_apply, Pi.single_apply]

lemma nrm_gen_mul (x : ι → Qd k) : Qd.nrm (fun r => Qd.gen k * x r) = Qd.nrm x := by
  simp only [Qd.nrm, Qd.ip]
  refine Finset.sum_congr rfl fun r _ => congrArg Qd.ct ?_
  rw [map_mul Qd.adj, show Qd.gen k * x r * (Qd.adj (Qd.gen k) * Qd.adj (x r)) =
    (Qd.gen k * Qd.adj (Qd.gen k)) * (x r * Qd.adj (x r)) by ring, Qd.gen_mul_adj, one_mul]

omit [Fintype ι] in
lemma rv_neg (x : ι → Qd k) : rv (fun r => -x r) = -rv x := by
  apply (WithLp.equiv 2 _).injective
  funext ri
  have h : ∀ a : Qd k, vR k (-a) = -vR k a := fun a => by
    rw [neg_eq_zero_sub, vR_sub, vR_zero, zero_sub]
  simp [rv, h]

/-- Multiplication by `X` on `ℝ^{ι × 2^k}` in the coordinates `rv`, as the block matrix
`diag(M_{2^k/1}(X))`. -/
def mulX (ι : Type) [Fintype ι] (k : ℕ) :
    EuclideanSpace ℝ (ι × Fin (2 ^ k)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Fin (2 ^ k)) where
  toFun v := WithLp.toLp 2 fun ri => ∑ i', Mml k (Qd.gen k) ri.2 i' * v (ri.1, i')
  map_add' v w := by
    apply (WithLp.equiv 2 _).injective
    funext ri
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    apply (WithLp.equiv 2 _).injective
    funext ri
    simp [Finset.mul_sum, mul_left_comm]

lemma mulX_rv (x : ι → Qd k) : mulX ι k (rv x) = rv fun r => Qd.gen k * x r := by
  apply (WithLp.equiv 2 _).injective
  funext ri
  obtain ⟨r, i⟩ := ri
  change ∑ i', Mml k (Qd.gen k) i i' * vR k (x r) i' = vR k (Qd.gen k * x r) i
  rw [← Mml_mulVec]
  rfl

/-- Multiplication by `X` is an isometry of `ℝ^{ι × 2^k}`. -/
def mulXIso (ι : Type) [Fintype ι] (k : ℕ) :
    EuclideanSpace ℝ (ι × Fin (2 ^ k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin (2 ^ k)) where
  toLinearMap := mulX ι k
  norm_map' v := by
    obtain ⟨x, rfl⟩ := rv_surjective (k := k) v
    rw [mulX_rv]
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_rv_sq, norm_rv_sq, nrm_gen_mul]

/-- **`‖B‖_GS` (`gsNormM`) is the Gram–Schmidt norm of `M_{2^k/1}(B)` with the columns in the
natural order of Definition 7** (`natCol`). By `MBcol_eq_natCol`, the columns of `M_{2^k/1}(B)`
are those of `natCol B`, permuted inside each block by `σ_k` and with the rows permuted by
`σ_k`; the row permutation is an isometry (`gramSchmidt_map`), and the order inside each block
does not change the maximum (`iSup_gramSchmidt_blockPerm`, with `X` = multiplication by `X`). -/
theorem gsNormM_eq_natCol (B : (ι → Qd k) × (ι → Qd k)) :
    gsNormM B = ⨆ col, ‖gramSchmidt ℝ (natCol B) col‖ := by
  set f : Fin (2 ^ (k + 1)) → EuclideanSpace ℝ (ι × Fin (2 ^ k)) := rowPerm ι k ∘ natCol B
  have hf : ∀ c (j : ℕ), j < 2 ^ k → ∀ (h : j < 2 ^ k), f (pc k (c, ⟨j, h⟩)) =
      rv fun r => ![B.1, B.2] c r * Qd.gen k ^ j := fun c j _ h => by
    simp only [f, Function.comp_apply, natCol, Equiv.symm_apply_apply, ← rv_eq_rowPerm]
  have hX1 : ∀ c (j : Fin (2 ^ k)) (h : (j : ℕ) + 1 < 2 ^ k),
      mulXIso ι k (f (pc k (c, j))) = f (pc k (c, ⟨j + 1, h⟩)) := fun c j h => by
    rw [hf c (j + 1) h h, show j = ⟨j, j.isLt⟩ from rfl, hf c j j.isLt j.isLt]
    change mulX ι k _ = _
    rw [mulX_rv]
    congr 1; funext r; ring
  have hX2 : ∀ c, mulXIso ι k (f (pc k (c, ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) one_pos⟩))) =
      -f (pc k (c, 0)) := fun c => by
    have h0 : (0 : Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ := rfl
    rw [hf c _ (Nat.sub_lt (Nat.two_pow_pos k) one_pos) (Nat.sub_lt (Nat.two_pow_pos k) one_pos),
      h0, hf c 0 (Nat.two_pow_pos k) (Nat.two_pow_pos k)]
    change mulX ι k _ = _
    rw [mulX_rv, ← rv_neg]
    congr 1; funext r
    have e : Qd.gen k * (![B.1, B.2] c r * Qd.gen k ^ (2 ^ k - 1)) =
        ![B.1, B.2] c r * Qd.gen k ^ 2 ^ k := by
      rw [show 2 ^ k = (2 ^ k - 1) + 1 from (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm,
        pow_succ]
      simp only [Nat.add_sub_cancel]; ring
    rw [e, Qd.gen_pow_two_pow, pow_zero]; ring
  have h1 := iSup_gramSchmidt_blockPerm f (mulXIso ι k) hX1 hX2 (bitRev k)
  have h2 : ∀ g : Fin (2 ^ (k + 1)) → EuclideanSpace ℝ (ι × Fin (2 ^ k)), ∀ i,
      ‖gramSchmidt ℝ (rowPerm ι k ∘ g) i‖ = ‖gramSchmidt ℝ g i‖ := fun g i => by
    rw [gramSchmidt_map, LinearIsometryEquiv.norm_map]
  rw [gsNormM, MBcol_eq_natCol]
  simp only [← Function.comp_assoc] at h1 ⊢
  rw [h1]
  exact iSup_congr fun i => h2 _ i

end Natural

end Falcon
