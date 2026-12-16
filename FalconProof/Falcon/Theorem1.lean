import FalconProof.Falcon.Game1

/-!
# Theorem 1 (unforgeability of CoreFalcon⁺)

For every adversary making at most `Q_s` signing and `Q_H` random-oracle queries, every
`C_s`, `a_u, a_p > 1` and every cap `L` on the signing loop:

`Adv^{UF-CMA} ≤ (r_u^{C_s} · (r_p^{C_s} · Adv^{(Q_H+1)-R-ISIS}(B))^{(a_p-1)/a_p})^{(a_u-1)/a_u}`
`           + ∑_{i=0}^{Q_s} C(C_s,i)(1-p)^{C_s-i} pⁱ + C_s (Q_H + C_s) / 2^k`,

where `r_u = max_{(·, h) ∈ TpdGen} R_{a_u}(U(R_q) ‖ Q_h)` (`rU`),
`r_p = max_{(B, ·) ∈ TpdGen, c ∈ R_q} R_{a_p}(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)}, s})` (`rP`)
and `p = p_PreSmp,β` (`pPreSmp`). The maxima are suprema; they are assumed finite, since with
the convention `∞ · 0 = 0` of `ℝ≥0∞` the bound would otherwise not follow from the proof.

Here `|Salt| = 2^k` for the salt space `{0,1}^k`; the abstract scheme allows any finite salt
space and the bound is stated with `|Salt|`.

The proof (`theorem1_games`) follows Figure 7 with the games `G₀ = ufcma`, `Thm1.game1`, …,
`Thm1.game5`: Claim 1 (`claim1`, `G₀ → G₁`), Claim 2 (`claim2`, `G₁ → G₂`), Claims 3 and 4
(`claim3`, `claim4`, Rényi hops through the tuple of `Tuple.lean`), Claim 5 (`claim5`,
`G₄ = G₅`) and Claim 6 (`claim6`, reduction to R-ISIS).
Claims 1–5 hold for every winning event; the freshness condition `(m*, ·) ∉ Q` is used only in
the proof of Claim 6. Remark 1 (`remark1`) is the same proof with Claim 6 proved for the
`UF-CMA⋆` freshness condition (`claim6_star`).
-/

open scoped ENNReal

noncomputable section

namespace Falcon

variable {SK PK M Salt C V T : Type}
  [DecidableEq PK] [DecidableEq M] [DecidableEq Salt] [Fintype Salt] [Nonempty Salt]
  [Fintype C] [Nonempty C] [DecidableEq C] [Inhabited Salt] [Inhabited C] [Inhabited T]

open St OC

namespace Scheme

variable (S : Scheme SK PK M Salt C V T)

/-! ### The samplers of `G₃` and `G₄` (Figure 7) -/

/-- `D_{Λ(B)_{(c,0)}, s}`: the preimage Gaussian conditioned on the coset `f_h⁻¹(c)`. -/
def dLat (pk : PK) : C → PMF V := condFib S.gauss (S.f pk)

/-- A signing repetition of `G₃` on a fresh point: `H'` samples `(s₁, s₂) ← D_{R,s}` and sets
`c := s₁ + s₂·h mod q`; the signing oracle then samples `(s₁, s₂) ← PreSmp(B, s, (c, 0))`. -/
def csG3 (sk : SK) (pk : PK) : PMF (C × V) :=
  S.gauss.bind fun v => (S.preSmp sk (S.f pk v)).map fun s => (S.f pk v, s)

/-- A signing repetition of `G₄` on a fresh point: as in `G₃`, but the signing oracle samples
`(s₁, s₂) ← D_{Λ(B)_{(c,0)}, s}`. -/
def csG4 (_sk : SK) (pk : PK) : PMF (C × V) :=
  S.gauss.bind fun v => (S.dLat pk (S.f pk v)).map fun s => (S.f pk v, s)

/-- In `G₃` and `G₄` the pair `(c, s)` is `c ← Q_h` followed by `s ← D(c)`. -/
lemma gauss_bind_eq_pjoint (pk : PK) (D : C → PMF V) :
    (S.gauss.bind fun v => (D (S.f pk v)).map fun s => (S.f pk v, s)) =
      pjoint (S.gauss.map (S.f pk)) D := by
  simp only [pjoint, PMF.bind_map, Function.comp_def]

/-! ### The Rényi quantities `r_u`, `r_p` of Theorem 1 -/

/-- `r_u = max_{(·, h) ∈ TpdGen} R_{a_u}(U(R_q) ‖ Q_h)`, with `Q_h` the distribution of
`s₁ + s₂·h mod q` for `(s₁, s₂) ← D_{R,s}` (the maximum is the supremum). -/
def rU (a : ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ S.gen.support, prenyi a (PMF.uniformOfFintype C) (S.gauss.map (S.f k.2))

/-- `r_p = max_{(B, ·) ∈ TpdGen, c ∈ R_q} R_{a_p}(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)}, s})`
(the maximum is the supremum). -/
def rP (a : ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ S.gen.support, ⨆ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c)

lemma prenyi_le_rU (a : ℝ) (k : SK × PK) (hk : S.gen k ≠ 0) :
    prenyi a (PMF.uniformOfFintype C) (S.gauss.map (S.f k.2)) ≤ S.rU a :=
  le_iSup₂ (f := fun k (_ : k ∈ S.gen.support) =>
    prenyi a (PMF.uniformOfFintype C) (S.gauss.map (S.f k.2))) k ((PMF.mem_support_iff _ _).2 hk)

lemma prenyi_le_rP (a : ℝ) (k : SK × PK) (hk : S.gen k ≠ 0) (c : C) :
    prenyi a (S.preSmp k.1 c) (S.dLat k.2 c) ≤ S.rP a :=
  (le_iSup (fun c => prenyi a (S.preSmp k.1 c) (S.dLat k.2 c)) c).trans
    (le_iSup₂ (f := fun k (_ : k ∈ S.gen.support) =>
      ⨆ c, prenyi a (S.preSmp k.1 c) (S.dLat k.2 c)) k ((PMF.mem_support_iff _ _).2 hk))

/-! ### The games `G₃` and `G₄` -/

namespace Thm1

/-- **The game `G₃` of Theorem 1** (`program`, Figure 7): `G₂` in which `H'` returns
`c := s₁ + s₂·h mod q` for `(s₁, s₂) ← D_{R,s}`. -/
def game3 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.game A false Cs L S.csG3 hashLazy

/-- **The game `G₄` of Theorem 1** (`preimagesampler`, Figure 7): `G₃` in which the signing
oracle samples `(s₁, s₂) ← D_{Λ(B)_{(c,0)}, s}` in place of `PreSmp(B, s, (c, 0))`. -/
def game4 (A : Adversary PK M Salt C T) (Cs L : ℕ) : PMF (Outcome PK M Salt C T) :=
  S.game A false Cs L S.csG4 hashLazy

end Thm1

/-! ### Claims 3, 4 and 5 -/

/-- **Claim 3.** For every `a_u ∈ (1, ∞)` and every event `E`,
`Pr[G₂ ⇒ 1] ≤ (r_u^{C_s} · Pr[G₃ ⇒ 1])^{(a_u-1)/a_u}` with
`r_u = max_{(·, h) ∈ TpdGen} R_{a_u}(U(R_q) ‖ Q_h)`. The underlying tuples are
`P̄ = ((B, h), c₁, …, c_{C_s})` with `cᵢ ← U(R_q)` and `Q̄` with `cᵢ := s₁ + s₂·h`,
`(s₁, s₂) ← D_{R,s}`; the game is the same randomised function of the tuple in `G₂` and `G₃`
(`game_eq_tupLaw`), and `tuple_hop` applies Lemmas 15, 16 and 14. The maximum is assumed finite
(`hr`). -/
theorem claim3 {a : ℝ} (ha : 1 < a) (hr : S.rU a ≠ ⊤) (A : Adversary PK M Salt C T)
    (Cs L : ℕ) (E : Set (Outcome PK M Salt C T)) :
    (Thm1.game2 S A Cs L).toOuterMeasure E ≤
      (S.rU a ^ Cs * (Thm1.game3 S A Cs L).toOuterMeasure E) ^ ((a - 1) / a) := by
  set use : SK × PK → C → PMF (C × V) := fun k c => (S.preSmp k.1 c).map (Prod.mk c)
  have e2 : Thm1.game2 S A Cs L =
      (tupleLaw (keyCond S.gen fun _ => PMF.uniformOfFintype C) (Cs + 1)).bind fun x =>
        S.gameT A Cs L use (tupKey Cs x) (tupList Cs x) :=
    S.game_eq_tupLaw A Cs L (fun _ => PMF.uniformOfFintype C) use
  have h3 : S.csG3 = fun sk pk => ((S.gauss.map (S.f pk))).bind (use (sk, pk)) := by
    funext sk pk
    rw [csG3, gauss_bind_eq_pjoint]
    rfl
  have e3 : Thm1.game3 S A Cs L =
      (tupleLaw (keyCond S.gen fun k => S.gauss.map (S.f k.2)) (Cs + 1)).bind fun x =>
        S.gameT A Cs L use (tupKey Cs x) (tupList Cs x) := by
    rw [Thm1.game3, h3]
    exact S.game_eq_tupLaw A Cs L (fun k => S.gauss.map (S.f k.2)) use
  rw [e2, e3]
  exact tuple_hop ha S.gen _ _ hr (fun k hk => S.prenyi_le_rU a k hk) Cs _ E

/-- **Claim 4.** For every `a_p ∈ (1, ∞)` and every event `E`,
`Pr[G₃ ⇒ 1] ≤ (r_p^{C_s} · Pr[G₄ ⇒ 1])^{(a_p-1)/a_p}` with
`r_p = max_{(B, ·) ∈ TpdGen, c ∈ R_q} R_{a_p}(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)}, s})`.
The proof is that of Claim 3 with the tuple `((B, h), (c₁, s₁), …, (c_{C_s}, s_{C_s}))`
(`pair_hop`, shared with Claim 9). The maximum is assumed finite (`hr`). -/
theorem claim4 {a : ℝ} (ha : 1 < a) (hr : S.rP a ≠ ⊤) (A : Adversary PK M Salt C T)
    (Cs L : ℕ) (E : Set (Outcome PK M Salt C T)) :
    (Thm1.game3 S A Cs L).toOuterMeasure E ≤
      (S.rP a ^ Cs * (Thm1.game4 S A Cs L).toOuterMeasure E) ^ ((a - 1) / a) := by
  have h3 : S.csG3 = fun sk pk => (pjoint (S.gauss.map (S.f pk)) (S.preSmp sk)).bind PMF.pure := by
    funext sk pk; rw [PMF.bind_pure]; exact S.gauss_bind_eq_pjoint pk _
  have h4 : S.csG4 = fun _ pk => (pjoint (S.gauss.map (S.f pk)) (S.dLat pk)).bind PMF.pure := by
    funext sk pk; rw [PMF.bind_pure]; exact S.gauss_bind_eq_pjoint pk _
  have e3 : Thm1.game3 S A Cs L =
      (tupleLaw (keyCond S.gen fun k => pjoint (S.gauss.map (S.f k.2)) (S.preSmp k.1))
        (Cs + 1)).bind fun x =>
          S.gameT A Cs L (fun _ => PMF.pure) (tupKey Cs x) (tupList Cs x) := by
    rw [Thm1.game3, h3]
    exact S.game_eq_tupLaw A Cs L (fun k => pjoint (S.gauss.map (S.f k.2)) (S.preSmp k.1))
      (fun _ => PMF.pure)
  have e4 : Thm1.game4 S A Cs L =
      (tupleLaw (keyCond S.gen fun k => pjoint (S.gauss.map (S.f k.2)) (S.dLat k.2))
        (Cs + 1)).bind fun x =>
          S.gameT A Cs L (fun _ => PMF.pure) (tupKey Cs x) (tupList Cs x) := by
    rw [Thm1.game4, h4]
    exact S.game_eq_tupLaw A Cs L (fun k => pjoint (S.gauss.map (S.f k.2)) (S.dLat k.2))
      (fun _ => PMF.pure)
  rw [e3, e4]
  exact pair_hop ha S.gen (fun k => S.gauss.map (S.f k.2)) (fun k => S.preSmp k.1)
    (fun k => S.dLat k.2) hr (fun k hk c => S.prenyi_le_rP a k hk c) Cs _ E

/-- `G₄` and `G₅` use the same sampler: `D_{Λ(B)_{(c,0)}, s}` is `D_{R,s}` conditioned on
`s₁ + s₂·h = c mod q`. -/
theorem csG4_eq_csG5 (sk : SK) (pk : PK) : S.csG4 sk pk = S.csG5 pk := by
  rw [csG4, gauss_bind_eq_pjoint]
  exact pjoint_condFib _ _

/-- **Claim 5.** `Pr[G₄ ⇒ 1] = Pr[G₅ ⇒ 1]` for every event `E`: the two games are the same
distribution (`csG4_eq_csG5`). -/
theorem claim5 (A : Adversary PK M Salt C T) (Cs L : ℕ) (E : Set (Outcome PK M Salt C T)) :
    (Thm1.game4 S A Cs L).toOuterMeasure E = (Thm1.game5 S A Cs L).toOuterMeasure E := by
  have h : Thm1.game4 S A Cs L = Thm1.game5 S A Cs L := by
    rw [Thm1.game4, Thm1.game5]
    congr 1; funext sk pk; exact S.csG4_eq_csG5 sk pk
  rw [h]

/-! ### Assembling Theorem 1 -/

/-- `x ≤ y` gives `x^{(a-1)/a} ≤ y^{(a-1)/a}` for `a > 1`. -/
lemma rpow_hop_mono {a : ℝ} (ha : 1 < a) {x y : ℝ≥0∞} (h : x ≤ y) :
    x ^ ((a - 1) / a) ≤ y ^ ((a - 1) / a) :=
  ENNReal.rpow_le_rpow h (div_nonneg (by linarith) (by linarith))

/-- The game sequence of Theorem 1 for a winning event `E` of the final outcome, given Claim 6
for `E`: Claims 1–5 bound `Pr_{G₀}[E]` by the bound of Theorem 1. -/
theorem theorem1_games (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au)
    (hap : 1 < ap) (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) (E : Outcome PK M Salt C T → Prop)
    (h6 : (Thm1.game5 S A Cs L).toOuterMeasure {x | E x ∧ Alive Cs x.2.2} ≤
      S.advISIS (QH + 1) (S.redB A Cs L)) :
    (S.ufcma A L).toOuterMeasure {x | E x} ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^ ((ap - 1) / ap))
          ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  set F : Set (Outcome PK M Salt C T) := {x | E x ∧ Alive Cs x.2.2}
  set coll : ℝ≥0∞ := (Cs : ℝ≥0∞) * ((Cs + QH : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)
  set bin : ℝ≥0∞ := binomCdf S.pPreSmp Cs (Qs + 1)
  calc (S.ufcma A L).toOuterMeasure {x | E x}
      -- Claim 1: `G₀ → G₁`
      ≤ (Thm1.game1 S A Cs L).toOuterMeasure {x | E x ∧ Alive1 Cs x.2.2} + bin :=
        (absDiff_le_iff.1 (S.claim1 A Cs L Qs QH hA E)).1
      -- Claim 2: `G₁ → G₂`
    _ ≤ ((Thm1.game2 S A Cs L).toOuterMeasure F + coll) + bin :=
        add_le_add_left (absDiff_le_iff.1 (S.claim2 A Cs L Qs QH hA E)).1 _
      -- Claim 3: `G₂ → G₃`
    _ ≤ ((S.rU au ^ Cs * (Thm1.game3 S A Cs L).toOuterMeasure F) ^ ((au - 1) / au) + coll) +
          bin := add_le_add_left (add_le_add_left (S.claim3 hau hru A Cs L F) _) _
      -- Claim 4: `G₃ → G₄`
    _ ≤ ((S.rU au ^ Cs * (S.rP ap ^ Cs * (Thm1.game4 S A Cs L).toOuterMeasure F) ^
          ((ap - 1) / ap)) ^ ((au - 1) / au) + coll) + bin :=
        add_le_add_left (add_le_add_left (rpow_hop_mono hau
          (mul_le_mul_right (S.claim4 hap hrp A Cs L F) _)) _) _
      -- Claim 5 (`G₄ = G₅`) and Claim 6: `Pr[G₅ ⇒ 1] ≤ Adv^{(Q_H+1)-R-ISIS}(B)`
    _ ≤ ((S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^
          ((ap - 1) / ap)) ^ ((au - 1) / au) + coll) + bin := by
        rw [S.claim5 A Cs L F]
        exact add_le_add_left (add_le_add_left (rpow_hop_mono hau (mul_le_mul_right
          (rpow_hop_mono hap (mul_le_mul_right h6 _)) _)) _) _
    _ = _ := by rw [Nat.add_comm QH Cs]; exact add_right_comm _ _ _

/-- **Theorem 1 (unforgeability of CoreFalcon⁺)**, signing loop capped at `L`. The last term is
`C_s (Q_H + C_s) / 2^k` for the salt space `{0,1}^k`, `|Salt| = 2^k`. The maxima `r_u` and
`r_p` are assumed finite (`hru`, `hrp`). -/
theorem theorem1_cap (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au)
    (hap : 1 < ap) (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advUF A L ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^ ((ap - 1) / ap))
          ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  S.theorem1_games A Cs L Qs QH hau hap hA hru hrp S.Win (S.claim6 A Cs L Qs QH hA)

/-- `Adv^{UF-CMA⋆}` (Remark 1): forgeries whose RO point was not programmed during a signing
query. -/
def advUFstar (A : Adversary PK M Salt C T) (L : ℕ) : ℝ≥0∞ :=
  (S.ufcma A L).toOuterMeasure {x | S.WinUFstar x}

/-- **Remark 1.** The bound of Theorem 1 holds for `Adv^{UF-CMA⋆}`: the proof of Theorem 1 uses
the freshness condition only in Claim 6, to exclude that `c*` corresponds to a signing query,
and this also follows from the `UF-CMA⋆` condition that `H(h, r*, m*)` was not programmed during
a signing query (`claim6_star`). -/
theorem remark1_cap (A : Adversary PK M Salt C T) (Cs L Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au)
    (hap : 1 < ap) (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advUFstar A L ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs L)) ^ ((ap - 1) / ap))
          ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) :=
  S.theorem1_games A Cs L Qs QH hau hap hA hru hrp S.WinUFstar (S.claim6_star A Cs L Qs QH hA)


/-! ### The uncapped signing loop -/

/-- `Adv^{UF-CMA}` for the paper's uncapped repeat loop: the limit superior, as the cap `L` tends
to infinity, of the advantage in the game whose loop is capped at `L`. If
`p_PreSmp,β > 0`, the limit superior is a limit, and it is the advantage in the game with the
uncapped loop, `ufcmaLim` (`advUF_tendsto` in `Uncapped.lean`). -/
def advUFlim (A : Adversary PK M Salt C T) : ℝ≥0∞ :=
  Filter.limsup (fun L => S.advUF A L) Filter.atTop

/-- `Adv^{UF-CMA⋆}` for the uncapped loop (Remark 1). If `p_PreSmp,β > 0`, the limit superior is
a limit, and it is the advantage in `ufcmaLim` (`advUFstar_tendsto` in `Uncapped.lean`). -/
def advUFstarLim (A : Adversary PK M Salt C T) : ℝ≥0∞ :=
  Filter.limsup (fun L => S.advUFstar A L) Filter.atTop

/-- **Theorem 1 (unforgeability of CoreFalcon⁺), uncapped signing loop.** For every `C_s`,
`a_u, a_p > 1`, with `r_u = max_{(·, h) ∈ TpdGen} R_{a_u}(U(R_q) ‖ Q_h)`,
`r_p = max_{(B, ·) ∈ TpdGen, c} R_{a_p}(PreSmp(B, s, (c, 0)) ‖ D_{Λ(B)_{(c,0)}, s})` (assumed
finite) and `p = p_PreSmp,β`. The reduction is `B := redB A Cs (Cs + 1)`: for every cap
`L > C_s`, `redB A Cs L = B` (`redB_eq`). -/
theorem theorem1_ufcma (A : Adversary PK M Salt C T) (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au)
    (hap : 1 < ap) (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advUFlim A ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs (Cs + 1))) ^
          ((ap - 1) / ap)) ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  rw [← S.limsup_redB A Cs fun B =>
    (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) B) ^ ((ap - 1) / ap)) ^ ((au - 1) / au)
      + binomCdf S.pPreSmp Cs (Qs + 1)
      + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L =>
    S.theorem1_cap A Cs L Qs QH hau hap hA hru hrp)

/-- **Remark 1, uncapped signing loop**, with `B := redB A Cs (Cs + 1)`. -/
theorem remark1 (A : Adversary PK M Salt C T) (Cs Qs QH : ℕ) {au ap : ℝ} (hau : 1 < au)
    (hap : 1 < ap) (hA : ∀ pk t, (A pk) t ≠ 0 → Bounded Qry.isSign Qs QH t)
    (hru : S.rU au ≠ ⊤) (hrp : S.rP ap ≠ ⊤) :
    S.advUFstarLim A ≤
      (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) (S.redB A Cs (Cs + 1))) ^
          ((ap - 1) / ap)) ^ ((au - 1) / au)
        + binomCdf S.pPreSmp Cs (Qs + 1)
        + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) := by
  rw [← S.limsup_redB A Cs fun B =>
    (S.rU au ^ Cs * (S.rP ap ^ Cs * S.advISIS (QH + 1) B) ^ ((ap - 1) / ap)) ^ ((au - 1) / au)
      + binomCdf S.pPreSmp Cs (Qs + 1)
      + (Cs : ℝ≥0∞) * ((QH + Cs : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)]
  exact Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L =>
    S.remark1_cap A Cs L Qs QH hau hap hA hru hrp)

end Scheme

end Falcon
