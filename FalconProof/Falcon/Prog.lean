import FalconProof.Falcon.Theorem1

/-!
# The games `G₂`–`G₅` of Theorem 2 (Figure 9)

From `G₂` on, the signing oracle calls `H'` instead of `H`: each repetition samples a salt `r`
and a fresh `c ← U(R_q)` without changing the RO table, and samples a preimage `s` of `c`. The
repetition is accepted if `‖s‖₂ ≤ β`. Only the accepted repetition programs `H(pk, r, m) := c`;
if `(pk, r, m)` is already in the table (`flag`), the game aborts. An abort is a raised flag
(`coll` or `ovr`): from then on all oracles return default answers and the game does not
output 1.

* `trialP budget Cs pk cs m`: one repetition, `(c, s) ← cs`; with `budget` it aborts once `C_s`
  preimages were sampled (Figure 9, lines `cnt ← cnt + 1`, `if cnt > C_s: abort`).
* `loopP`, `implP`, `gameP`: the repeat loop, the oracles and the games.
* `Thm2.game1`–`Thm2.game5`: `G₁` (`G₀` with the event `Thm2.Win1`), `G₂ = (csReal)`,
  `G₃ = G₂ + budget`, `G₄ = G₃` with `D_{Λ_c}` in place of
  `PreSmp` (`jSP`), `G₅ = G₄` without the budget.
* `SufWin`, `advSUF`: the SUF-CMA game; `EvB`: the event of Claims 7–11.
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [DecidableEq T] [Fintype Salt]
  [Nonempty Salt] [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C]
  [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- The end of a repetition with salt `r` and sample `(c, s)`: if `‖s‖₂ ≤ β`, check `flag`
(abort if `(pk, r, m)` is in the table) and otherwise program `H(pk, r, m) := c`. -/
def outP (pk : PK) (m : M) (st : St PK M Salt C T) (r : Salt) (cv : C × V) :
    Option (Salt × T) × St PK M Salt C T :=
  if S.short cv.2 then
    match List.lookup (pk, r, m) st.tab with
    | some _ => (none, { st with cnt := st.cnt + 1, coll := true })
    | none => (some (r, S.proj cv.2), { st with
        tab := ((pk, r, m), cv.1) :: st.tab, cnt := st.cnt + 1, prog := (pk, r, m) :: st.prog })
  else (none, { st with cnt := st.cnt + 1 })

/-- One repetition without the budget: `r ← U`, `(c, s) ← cs`. -/
def trialPCore (pk : PK) (cs : PMF (C × V)) (m : M) (st : St PK M Salt C T) :
    PMF (Option (Salt × T) × St PK M Salt C T) :=
  (PMF.uniformOfFintype Salt).bind fun r => cs.map (S.outP pk m st r)

/-- One repetition; with `budget`, it aborts once `C_s` preimages were sampled. -/
def trialP (budget : Bool) (Cs : ℕ) (pk : PK) (cs : PMF (C × V)) (m : M)
    (st : St PK M Salt C T) : PMF (Option (Salt × T) × St PK M Salt C T) :=
  if budget = true ∧ Cs ≤ st.cnt then PMF.pure (none, { st with ovr := true })
  else S.trialPCore pk cs m st

end Scheme

/-- The repeat loop of the signing oracle with at most `ℓ` further repetitions. The paper's loop
has no cap. When the repetitions run out, `G₂` returns a default signature, as the real game does
(`signLoop`), and `G₃`–`G₅` abort (`cap = true`). In `G₃` and `G₄` the budget `C_s < L` aborts
first. In `G₅` the abort stands for a loop that does not terminate, which never lets the game
output 1. -/
def loopP (cap : Bool) (tr : St PK M Salt C T → PMF (Option (Salt × T) × St PK M Salt C T))
    (m : M) : ℕ → St PK M Salt C T → PMF ((Salt × T) × St PK M Salt C T)
  | 0, st => PMF.pure (default, if cap then { st with ovr := true } else st.addSig m default)
  | ℓ + 1, st => (tr st).bind fun y =>
      if y.2.ok = false then PMF.pure (default, y.2)
      else match y.1 with
        | some σ => PMF.pure (σ, y.2.addSig m σ)
        | none => loopP cap tr m ℓ y.2

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-- The signing oracle of `G₂`–`G₅`. -/
def signImplP (budget cap : Bool) (Cs L : ℕ) (pk : PK) (cs : PMF (C × V))
    (st : St PK M Salt C T) (m : M) : PMF ((Salt × T) × St PK M Salt C T) :=
  if st.ok = false then PMF.pure (default, st)
  else loopP cap (S.trialP budget Cs pk cs m) m L st

/-- Oracles of `G₂`–`G₅`. -/
def implP (budget cap : Bool) (Cs L : ℕ) (pk : PK) (cs : PMF (C × V)) :
    Impl (Qry PK M Salt) (Ans PK M Salt C T) (St PK M Salt C T) := fun q st =>
  match q with
  | .sign m => S.signImplP budget cap Cs L pk cs st m
  | .hash x => hashImpl false (hashLazy (C := C)) st x

/-- The games `G₂`–`G₅` of Theorem 2. -/
def gameP (A : Adversary PK M Salt C T) (budget cap : Bool) (Cs L : ℕ)
    (cs : SK → PK → PMF (C × V)) : PMF (Outcome PK M Salt C T) :=
  S.gen.bind fun k => (A k.2).bind fun t =>
    (run (S.implP budget cap Cs L k.2 (cs k.1 k.2)) (withVer k.2 t) St.init).map fun x => (k.2, x)

/-- The sampler of `G₄` and `G₅`: `c ← U(R_q)`, `s ← D_{Λ_c}` (Figure 9, lines `c := H'(h, r, m)`
and `(s₁, s₂) ← D_{Λ(B)_{(c,0)}, s}`). -/
def jSP (pk : PK) : PMF (C × V) := pjoint (PMF.uniformOfFintype C) (S.dLat pk)

namespace Thm2

/-- **The game `G₂` of Theorem 2** (`coll`, Figure 9). -/
def game2 (A : Adversary PK M Salt C T) (L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.gameP A false false 0 L S.csReal

/-- **The game `G₃` of Theorem 2** (`repeatmax`): `G₂` with the budget `C_s`. -/
def game3 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.gameP A true true Cs L S.csReal

/-- **The game `G₄` of Theorem 2** (`preimagesampler`): `G₃` with `D_{Λ_c}` in place of
`PreSmp`. -/
def game4 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.gameP A true true Cs L fun _ pk => S.jSP pk

/-- **The game `G₅` of Theorem 2** (`repeatmaxR`): `G₄` without the budget. -/
def game5 (A : Adversary PK M Salt C T) (L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.gameP A false true 0 L fun _ pk => S.jSP pk

end Thm2

lemma gameP_prob (A : Adversary PK M Salt C T) (budget cap : Bool) (Cs L : ℕ)
    (cs : SK → PK → PMF (C × V)) (E : Outcome PK M Salt C T → Prop) :
    (S.gameP A budget cap Cs L cs).toOuterMeasure {x | E x} =
      ∑' k, S.gen k * ∑' t, (A k.2) t *
        (run (S.implP budget cap Cs L k.2 (cs k.1 k.2)) (withVer k.2 t) St.init).toOuterMeasure
          {x | E (k.2, x)} := by
  simp only [gameP, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  rfl

/-- **SUF-CMA win** (Figure 3): the forgery verifies and `(m*, σ*)` was never output by `Sgn`. -/
def SufWin (x : Outcome PK M Salt C T) : Prop :=
  S.short (S.comp x.1 x.2.1.2 x.2.1.1.2.2) = true ∧
    (x.2.1.1.1, (x.2.1.1.2.1, x.2.1.1.2.2)) ∉ x.2.2.sgd

/-- `Adv^{SUF-CMA}_{CoreFalcon⁺, A}` (Definition 2). -/
def advSUF (A : Adversary PK M Salt C T) (L : ℕ) : ℝ≥0∞ :=
  (S.ufcma A L).toOuterMeasure {x | S.SufWin x}

/-- The RO point `(pk, r*, m*)` of the forgery. -/
def fpt (x : Outcome PK M Salt C T) : PK × Salt × M := (x.1, x.2.1.1.2.1, x.2.1.1.1)

/-- The event of `G₁`–`G₅`: a strong forgery whose RO point was programmed during a signing
query, in a game that did not abort. -/
def EvB (x : Outcome PK M Salt C T) : Prop :=
  S.SufWin x ∧ fpt x ∈ x.2.2.prog ∧ x.2.2.ok = true

/-- Strong forgeries on RO points not created by signing are `UF-CMA⋆` forgeries. -/
lemma sufWin_notProg_imp {x : Outcome PK M Salt C T} (h : S.SufWin x)
    (hp : fpt x ∉ x.2.2.prog) : S.WinUFstar x := ⟨h.1, hp⟩

namespace Thm2

/-- **The game `G₁` of Theorem 2** (`unf`, Figure 9): the real game `G₀`, in which a strong
forgery wins only if its RO point was programmed during a signing query (`Win1`). As a
distribution it is `G₀`. -/
def game1 (A : Adversary PK M Salt C T) (L : ℕ) : PMF (Outcome PK M Salt C T) := S.ufcma A L

/-- The winning event of `G₁`: a strong forgery whose RO point `(pk, r*, m*)` was programmed
during a signing query. -/
def Win1 (x : Outcome PK M Salt C T) : Prop := S.SufWin x ∧ fpt x ∈ x.2.2.prog

end Thm2

/-- **Theorem 2, first hop.** `|Pr[G₀ ⇒ 1] - Pr[G₁ ⇒ 1]| ≤ Adv^{UF-CMA⋆}`: `G₁` keeps only
the strong forgeries whose RO point was programmed during a signing query, and the others are
`UF-CMA⋆` forgeries. -/
theorem thm2_hop1 (A : Adversary PK M Salt C T) (L : ℕ) :
    absDiff (S.advSUF A L) ((Thm2.game1 S A L).toOuterMeasure {x | Thm2.Win1 S x}) ≤
      S.advUFstar A L := by
  rw [absDiff_le_iff]
  constructor
  · rw [add_comm]
    refine (MeasureTheory.measure_mono fun x (hx : S.SufWin x) => ?_).trans
      (MeasureTheory.measure_union_le _ _)
    by_cases hp : fpt x ∈ x.2.2.prog
    · exact Or.inr ⟨hx, hp⟩
    · exact Or.inl (S.sufWin_notProg_imp hx hp)
  · exact le_add_right (MeasureTheory.measure_mono fun x (hx : Thm2.Win1 S x) => hx.1)

end Scheme

end Falcon
