import FalconProof.Game.Lemmas
import FalconProof.Game.Binomial

/-!
# CoreFalcon+ (Figure 6) and the games of Theorem 1 (Figure 7)

The scheme is abstracted over its components, exactly as in Section 4: a trapdoor generator,
a preimage sampler, and the NTRU function `f_h(s₁, s₂) = s₁ + s₂·h mod q`.

* Signatures are `σ = (r, s₂)`; verification recomputes `s₁ := c − s₂·h` via `comp` and
  checks `‖(s₁, s₂)‖ ≤ β` (`short`). The structural facts `f_h(comp(h, c, s₂)) = c` and
  `proj(comp(h, c, s₂)) = s₂` are fields of the scheme (`f_comp`, `proj_comp`).
* `pPreSmp`: `p_PreSmp,β`, the minimum over keys and syndromes of the probability that
  `PreSmp` returns a short preimage.
* The random oracle `H(pk, r, m)` is lazily sampled with a table.
* `Sgn⁺` samples a fresh salt **inside** the repeat loop. The loop is capped at `L` iterations
  (after which a default signature is returned); all results hold uniformly in `L`.

All games share one oracle implementation `impl`, parameterised by
* `pre`: the preimage sampler `PreSmp(B, s, (·, 0))`, used only by ghost-mode signing on an
  already-defined RO point; dead-mode games never call it (so the reduction needs no `sk`).
* `ghost`: if `true` (the real game `G₀`), the bookkeeping flags `ovr` (more than `C_s`
  preimages sampled) and `coll` (a signing salt hits an existing RO entry) are only *recorded*
  and never influence behaviour; if `false` (games `G₂`–`G₅`) the game enters a dead mode
  as soon as a flag is raised, in which all oracles return default answers.
* `cs : PMF (C × V)`: how a signing trial samples the pair `(c, s)` on a fresh RO point:
  `G₂: c ← U(R_q), s ← PreSmp(c)`; `G₃: c ← f_h(D_{R,s}), s ← PreSmp(c)`;
  `G₄: c ← f_h(D_{R,s}), s ← D_{Λ_c}`; `G₅: s ← D_{R,s}, c := f_h(s)`.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

/-- The components of CoreFalcon⁺. -/
structure Scheme (SK PK M Salt C V T : Type) where
  /-- `TpdGen(α, q)`, returning `(B, h)`. -/
  gen : PMF (SK × PK)
  /-- `f_h(s₁, s₂) = s₁ + s₂ · h mod q`. -/
  f : PK → V → C
  /-- `‖(s₁, s₂)‖₂ ≤ β`. -/
  short : V → Bool
  /-- `(s₁, s₂) ↦ s₂`. -/
  proj : V → T
  /-- `(h, c, s₂) ↦ (c − s₂·h mod q, s₂)`. -/
  comp : PK → C → T → V
  /-- `PreSmp(B, s, (c, 0))`. -/
  preSmp : SK → C → PMF V
  /-- The Gaussian `D_{R,s} × D_{R,s}` on preimages. -/
  gauss : PMF V
  /-- `f_h(c − s₂·h mod q, s₂) = c`: the recomputed `s₁` gives a preimage of `c`. -/
  f_comp : ∀ pk c t, f pk (comp pk c t) = c
  /-- The second component of `(c − s₂·h mod q, s₂)` is `s₂`. -/
  proj_comp : ∀ pk c t, proj (comp pk c t) = t

/-- Oracle queries: signing `Sgn(m)` and random oracle `H(pk, r, m)`. -/
inductive Qry (PK M Salt : Type)
  | sign (m : M)
  | hash (x : PK × Salt × M)

variable {SK PK M Salt C V T : Type}

/-- Answer types: a signature `(r, s₂)` or a hash value. -/
def Ans (PK M Salt C T : Type) : Qry PK M Salt → Type
  | .sign _ => Salt × T
  | .hash _ => C

instance [Inhabited Salt] [Inhabited C] [Inhabited T] :
    (q : Qry PK M Salt) → Inhabited (Ans PK M Salt C T q)
  | .sign _ => ⟨(default : Salt × T)⟩
  | .hash _ => ⟨(default : C)⟩

/-- Is this a signing query? -/
def Qry.isSign : Qry PK M Salt → Bool
  | .sign _ => true
  | .hash _ => false

/-- Game state: RO table, signed messages, preimage counter, fresh-hash counter, flags, and the
RO points created by signing trials (`prog`). -/
structure St (PK M Salt C T : Type) where
  tab : List ((PK × Salt × M) × C)
  sgd : List (M × (Salt × T))
  cnt : ℕ
  nh : ℕ
  ovr : Bool
  coll : Bool
  prog : List (PK × Salt × M)

namespace St

/-- The initial state. -/
def init : St PK M Salt C T := ⟨[], [], 0, 0, false, false, []⟩

/-- No flag raised. -/
def ok (st : St PK M Salt C T) : Bool := !st.ovr && !st.coll

/-- Record a signed message. -/
def addSig (st : St PK M Salt C T) (m : M) (σ : Salt × T) : St PK M Salt C T :=
  { st with sgd := (m, σ) :: st.sgd }

@[simp] lemma addSig_ok (st : St PK M Salt C T) (m : M) (σ : Salt × T) :
    (st.addSig m σ).ok = st.ok := rfl
@[simp] lemma addSig_cnt (st : St PK M Salt C T) (m : M) (σ : Salt × T) :
    (st.addSig m σ).cnt = st.cnt := rfl
@[simp] lemma addSig_tab (st : St PK M Salt C T) (m : M) (σ : Salt × T) :
    (st.addSig m σ).tab = st.tab := rfl

end St

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- `p_PreSmp,β = min_{(B,·) ∈ TpdGen, c ∈ R_q} Pr_{s ← PreSmp(B, s, (c, 0))}[‖s‖₂ ≤ β]`
(the minimum is the infimum). -/
noncomputable def pPreSmp : ℝ≥0∞ :=
  ⨅ k ∈ S.gen.support, ⨅ c, (S.preSmp k.1 c).toOuterMeasure {v | S.short v = true}

lemma pPreSmp_le (k : SK × PK) (hk : S.gen k ≠ 0) (c : C) :
    S.pPreSmp ≤ (S.preSmp k.1 c).toOuterMeasure {v | S.short v = true} :=
  (iInf₂_le k ((PMF.mem_support_iff _ _).2 hk)).trans (iInf_le _ c)

lemma pPreSmp_le_one [Nonempty C] : S.pPreSmp ≤ 1 := by
  obtain ⟨k, hk⟩ := S.gen.support_nonempty
  refine (S.pPreSmp_le k ((PMF.mem_support_iff _ _).1 hk) (Classical.arbitrary C)).trans ?_
  calc _ ≤ (S.preSmp k.1 (Classical.arbitrary C)).toOuterMeasure Set.univ :=
        (S.preSmp k.1 (Classical.arbitrary C)).toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

/-- `p_PreSmp,β ≥ p` from a lower bound for every key and syndrome. -/
lemma le_pPreSmp {p : ℝ≥0∞}
    (h : ∀ k, S.gen k ≠ 0 → ∀ c, p ≤ (S.preSmp k.1 c).toOuterMeasure {v | S.short v = true}) :
    p ≤ S.pPreSmp :=
  le_iInf₂ fun k hk => le_iInf fun c => h k ((PMF.mem_support_iff _ _).1 hk) c

end Scheme

variable [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [Inhabited Salt] [Inhabited C] [Inhabited T]

/-- The lazily-sampled random oracle (alive behaviour). -/
def hashLazy (st : St PK M Salt C T) (x : PK × Salt × M) : PMF (C × St PK M Salt C T) :=
  match List.lookup x st.tab with
  | some c => PMF.pure (c, st)
  | none => (PMF.uniformOfFintype C).map fun c =>
      (c, { st with tab := (x, c) :: st.tab, nh := st.nh + 1 })

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- Outcome of one sampling trial `(c, s)` on a fresh RO point with salt `r`. -/
def trialOut (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V) :
    Option (Salt × T) × St PK M Salt C T :=
  (if S.short cv.2 then some (r, S.proj cv.2) else none,
    { st with
      tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1, prog := (pk, r, m) :: st.prog })

/-- Core of one trial from state `st₁`: pick a salt, compute `c = H(pk, r, m)`, sample. -/
def trialCore (ghost : Bool) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st₁ : St PK M Salt C T) : PMF (Option (Salt × T) × St PK M Salt C T) :=
  (PMF.uniformOfFintype Salt).bind fun r =>
    match List.lookup (pk, r, m) st₁.tab with
    | some c =>
      if ghost then (pre c).map fun s =>
          (if S.short s then some (r, S.proj s) else none,
            { st₁ with coll := true, cnt := st₁.cnt + 1 })
      else PMF.pure (none, { st₁ with coll := true })
    | none => cs.map (trialOut S pk m st₁ r)

/-- One iteration of the `Sgn⁺` repeat loop: pick a salt, compute `c = H(pk, r, m)`, sample a
preimage. Returns `some (r, s₂)` if the preimage is short. In ghost mode (the real game) this is
exactly one iteration of `Sgn⁺`; in dead mode, if `C_s` preimages were already sampled the flag
`ovr` is raised and the game dies. -/
def trial (ghost : Bool) (Cs : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) : PMF (Option (Salt × T) × St PK M Salt C T) :=
  if ghost then S.trialCore true pre pk cs m st
  else if Cs ≤ st.cnt then PMF.pure (none, { st with ovr := true })
  else S.trialCore false pre pk cs m st

/-- The `Sgn⁺` repeat loop with at most `ℓ` further iterations. -/
def signLoop (ghost : Bool) (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) : ℕ → St PK M Salt C T → PMF ((Salt × T) × St PK M Salt C T)
  | 0, st => PMF.pure (default, st.addSig m default)
  | ℓ + 1, st => (tr st).bind fun y =>
      if ghost = false ∧ y.2.ok = false then PMF.pure (default, y.2)
      else match y.1 with
        | some σ => PMF.pure (σ, y.2.addSig m σ)
        | none => signLoop ghost tr m ℓ y.2

/-- The signing oracle `Sgn(m)`. -/
def signImpl (ghost : Bool) (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (st : St PK M Salt C T) (m : M) : PMF ((Salt × T) × St PK M Salt C T) :=
  if ghost = false ∧ st.ok = false then PMF.pure (default, st)
  else signLoop ghost (S.trial ghost Cs pre pk cs m) m L st

/-- The random oracle `H(pk, r, m)`. -/
def hashImpl (ghost : Bool)
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T))
    (st : St PK M Salt C T) (x : PK × Salt × M) : PMF (C × St PK M Salt C T) :=
  if ghost = false ∧ st.ok = false then PMF.pure (default, st) else hashF st x

/-- The oracle implementation shared by all games. -/
def impl (ghost : Bool) (Cs L : ℕ) (pre : C → PMF V) (pk : PK) (cs : PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T) := fun q st =>
  match q with
  | .sign m => S.signImpl ghost Cs L pre pk cs st m
  | .hash x => hashImpl ghost hashF st x

/-- Forgery output `(m*, r*, s₂*)` followed by the verification query `c* = H(pk, r*, m*)`. -/
def withVer (pk : PK) (t : OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T)) :
    OC (Qry PK M Salt) (Ans PK M Salt C T) ((M × Salt × T) × C) :=
  t.bind fun o => .query (.hash (pk, o.2.1, o.1)) fun c => .ret (o, c)

/-- A UF-CMA adversary: given `pk`, a distribution over query trees. -/
abbrev Adversary (PK M Salt C T : Type) :=
  PK → PMF (OC (Qry PK M Salt) (Ans PK M Salt C T) (M × Salt × T))

/-- Final outcome of a game: public key, forgery with its hash value, final state. -/
abbrev Outcome (PK M Salt C T : Type) := PK × (((M × Salt × T) × C) × St PK M Salt C T)

/-- The forgery verifies and `m*` was never signed. -/
def Win (x : Outcome PK M Salt C T) : Prop :=
  S.short (S.comp x.1 x.2.1.2 x.2.1.1.2.2) = true ∧ x.2.1.1.1 ∉ x.2.2.sgd.map Prod.fst

/-- The `UF-CMA⋆` win event of Remark 1: the forgery verifies and its RO point `(pk, r*, m*)`
was not programmed during a signing query (`m*` may have been signed). -/
def WinUFstar (x : Outcome PK M Salt C T) : Prop :=
  S.short (S.comp x.1 x.2.1.2 x.2.1.1.2.2) = true ∧ (x.1, x.2.1.1.2.1, x.2.1.1.1) ∉ x.2.2.prog

/-- Run an adversary in the game defined by `ghost`, `cs`, `hashF`. -/
def game (A : Adversary PK M Salt C T) (ghost : Bool) (Cs L : ℕ)
    (cs : SK → PK → PMF (C × V))
    (hashF : St PK M Salt C T → PK × Salt × M → PMF (C × St PK M Salt C T)) :
    PMF (Outcome PK M Salt C T) :=
  S.gen.bind fun k => (A k.2).bind fun t =>
    (run (impl S ghost Cs L (S.preSmp k.1) k.2 (cs k.1 k.2) hashF) (withVer k.2 t) St.init).map
      fun x => (k.2, x)

/-- The real sampler for a fresh RO point: `c ← U(R_q)`, `s ← PreSmp(B, s, (c, 0))`. -/
def csReal (sk : SK) (_pk : PK) : PMF (C × V) :=
  pjoint (PMF.uniformOfFintype C) (S.preSmp sk)

/-- **The UF-CMA game for CoreFalcon⁺ (Definition 2, Figure 3) with signing loop capped at
`L`.** (Ghost mode ignores the budget argument, which is set to `0`; see `ufcma_eq_game`.) -/
def ufcma (A : Adversary PK M Salt C T) (L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.game A true 0 L S.csReal hashLazy

/-- The real game does not depend on the budget `C_s`. -/
lemma ufcma_eq_game (A : Adversary PK M Salt C T) (L Cs : ℕ) :
    S.ufcma A L = S.game A true Cs L S.csReal hashLazy := rfl

/-- `Adv^{UF-CMA}_{CoreFalcon⁺, A}` (Definition 2). -/
def advUF (A : Adversary PK M Salt C T) (L : ℕ) : ℝ≥0∞ :=
  (S.ufcma A L).toOuterMeasure {x | S.Win x}

end Scheme

end Falcon
