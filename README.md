# A Closer Look at Falcon: Lean formalisation

A formalisation in Lean with Mathlib of *A Closer Look at Falcon* (Fouque, Gajland, de Groote,
Janneck, Kiltz; [IACR ePrint 2024/1769](https://eprint.iacr.org/2024/1769), EUROCRYPT 2026).

```
lake exe cache get   # once: download prebuilt Mathlib
lake build
```

Toolchain: Lean 4.34.1, Mathlib v4.34.1. The main theorems depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`); check with `#print axioms`.

## Layout

| Folder | Contents |
|---|---|
| [`FalconProof/Renyi/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Renyi) | Rényi divergence and relative error: Lemmas 6, 10, 11, 13–16 |
| [`FalconProof/Lattice/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Lattice) | Gaussians, NTRU lattices: Lemma 1, Lemmas 8, 9, Corollary 2 |
| [`FalconProof/Game/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Game) | oracle computations, identical-until-bad, binomial bounds |
| [`FalconProof/Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) | CoreFalcon⁺, the games, Theorems 1 and 2, Remark 1, Claims 1–11 |
| [`FalconProof/Params/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Params) | Section 5: Lemma 12, Corollaries 3–6, Table 3, §5.4 |
| [`FalconProof/Sampler/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Sampler) | Appendix F: Klein sampler, FFT tower, ffLDL, FFO sampler |
| [`FalconProof/Instance/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Instance) | Falcon⁺-512 and Falcon⁺-1024 with the FFO sampler; Lemma 3 |
| [`FalconProof/Cited/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Cited) | proofs of cited lattice results |

## What is proved

| Paper | Lean | Folder |
|---|---|---|
| Thm. 1 (UF-CMA) | [`theorem1_ufcma`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Theorem1.lean#L278) | [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |
| Proof of Thm. 1: Fig. 7, Claims 1–6, Fig. 8 | [`game1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Game1.lean#L112), [`claim1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Game1.lean#L793)–[`claim6`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim6.lean#L653), [`redB`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim6.lean#L111), [`theorem1_games`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Theorem1.lean#L190) | [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |
| Remark 1 (UF-CMA⋆) | [`remark1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Theorem1.lean#L294), [`claim6_star`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim6.lean#L670), [`advUFstar`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Theorem1.lean#L241) | [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |
| Thm. 2 (SUF-CMA) | [`theorem2_sufcma`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Theorem2.lean#L99) | [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |
| Proof of Thm. 2: Fig. 9, first hop, Claims 7–11, Fig. 10 | [`thm2_hop1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Prog.lean#L171), [`Thm2.game1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Prog.lean#L160)–[`Thm2.game5`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Prog.lean#L120), [`claim7_proof`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim7.lean#L1615), [`claim8`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/ProgHops.lean#L706)–[`claim11`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim11.lean#L449), [`redC`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim11.lean#L104) | [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |
| Def. 3, Lemma 1 | [`anticirc_apply`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Lattice/NTRU.lean#L91), [`lemma1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Lattice/NTRU.lean#L122) | [`Lattice/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Lattice) |
| Lemmas 6, 10, 11, 13–16 | [`lemma6`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Renyi/RelErr.lean#L370), [`lemma10`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Renyi/RelErr.lean#L113), [`lemma11`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Renyi/RelErr.lean#L451), [`lemma13`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Renyi/PMF.lean#L314)–[`lemma16`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Renyi/PMF.lean#L402) | [`Renyi/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Renyi) |
| Lemmas 8, 9, Cor. 2 | [`lemma8`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Lattice/Lemma8.lean#L60), [`lemma9`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Lattice/Lemma9.lean#L116), [`cor2`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Lattice/Cor2.lean#L46) | [`Lattice/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Lattice) |
| Algorithms 1–3, Lemmas 17–22, Lemma 7, Cor. 1 (Appendix F) | [`klein`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/Klein.lean#L269), [`ffLDL`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/Tower.lean#L433), [`ffSampling`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/FFO.lean#L65), [`lemma17`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/Klein.lean#L230)–[`lemma22`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/FFO.lean#L258), [`lemma7`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/Preimage.lean#L231), [`cor1`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Sampler/Preimage.lean#L247) | [`Sampler/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Sampler) |
| Lemma 12 | [`lemma12_512`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Lemma12.lean#L266), [`lemma12_1024`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Lemma12.lean#L286) | [`Params/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Params) |
| Cor. 3–6, Table 3 | [`cor3`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Table3.lean#L388)–[`cor6`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Table3.lean#L471), [`table3_512_64`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Table3.lean#L708), [`table3_512_58`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Table3.lean#L779), [`table3_1024_64`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Table3.lean#L857) | [`Params/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Params) |
| §5.4, strong unforgeability | [`sec54_suf_512_64`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Sec54SUF.lean#L232), [`sec54_suf_512_58`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Sec54SUF.lean#L333), [`sec54_suf_1024_64`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Params/Sec54SUF.lean#L439) | [`Params/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Params) |
| Falcon⁺-512 and Falcon⁺-1024 with the FFO sampler: Theorems 1, 2, Remark 1 | [`falconP`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/ParamSets.lean#L64), [`preSmpFFO`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/PreSmp.lean#L83), [`theorem1_falcon512`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L176), [`theorem1_falcon1024`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L192), [`remark1_falcon512`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L208), [`remark1_falcon1024`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L224), [`theorem2_falcon512`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L240), [`theorem2_falcon1024`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L262) | [`Instance/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Instance) |
| Falcon⁺-512 and Falcon⁺-1024: Lemma 12, Cor. 3–6, Table 3, §5.4 | [`lemma12_512_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L242), [`lemma12_1024_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L262), [`cor3_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L290)–[`cor6_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Theorems.lean#L359), [`table3_512_64_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L288), [`table3_512_58_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L320), [`table3_1024_64_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L352), [`sec54_suf_512_64_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L387), [`sec54_suf_512_58_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L421), [`sec54_suf_1024_64_falcon`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/Table3.lean#L455) | [`Instance/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Instance) |
| Lemma 3, for a key generator defined in Lean | [`falconTpdGen`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/TpdGen.lean#L276), [`falconTpdGen_lemma3`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Instance/TpdGen.lean#L280); the versions of the theorems above without Lemma 3 as a hypothesis carry the suffix _tpdGen | [`Instance/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Instance) |
| Cited results | Lemma 2 ([`lemma2`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/LatticeGauss.lean#L446)), Lemma 4 ([`lemma4`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/Lemma4.lean#L35)), Lemma 5 ([`lemma5`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/LatticeGauss.lean#L322)), [MR04, Lemma 4.4] ([`mr04_lemma44`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/MR04.lean#L76)), [DD18, Lemma 10] ([`dadDucL2_hidx`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/DadDucL2.lean#L30)), [GPV08, Lemma 3.1] ([`gpv08_lemma31`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Cited/GPV08.lean#L190)), Claim 7 [BBD+23] ([`claim7_proof`](https://github.com/GaPhil/falcon-proof/blob/main/FalconProof/Falcon/Claim7.lean#L1615)) | [`Cited/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Cited), [`Falcon/`](https://github.com/GaPhil/falcon-proof/tree/main/FalconProof/Falcon) |

The only assumption is the concrete hardness of the two lattice problems, the multi-target problem
(Q_H + 1)-R-ISIS and the second-preimage problem Q_s-R-SPISIS: the bit-security theorems take
`Adv ≤ t_A·2^-λ` for both as hypotheses (`hISIS`, `hSPISIS`), with λ from the lattice-estimator.

## Lattice-estimator figures

The paper (§5.1) assumes that t-R-ISIS and t-R-SPISIS instances are as hard as random SIS instances,
with t = Q_H + 1 for the multi-target problem of Theorem 1 and t = Q_s for the second-preimage
problem of Theorem 2. It estimates SIS with the lattice-estimator's `SIS.estimate.rough()`, which
uses the core-SVP methodology (Figure 11): 2^121.2 for Falcon⁺-512 and 2^279.2 for Falcon⁺-1024.
[`estimator/falcon_sis.sage`](https://github.com/GaPhil/falcon-proof/blob/main/estimator/falcon_sis.sage) reproduces both with estimator commit
[`67e4e7d`](https://github.com/malb/lattice-estimator/commit/67e4e7d7f658b572128c22698a0fb6226e1e8358) (27 November 2026).
The Lean theorems state this assumption for the two reductions B and C, as `Adv ≤ t_A·2^-λ` for
an adversary A running in time t_A, with λ = 120 and λ = 278, the estimates rounded down.

## Modelling choices

- Games are probability distributions over the runs of the adversary with its oracles; the random
  oracle is lazily sampled. Running times are not modelled, and bit security is stated as a success
  ratio `Adv/t ≤ 2^-κ`.
- The games cap the signing loop at `L` repetitions; the advantages are the limit as `L` tends to
  infinity, which equals the advantage without a cap (`Falcon/Uncapped.lean`).
- Key generation does not model NTRUSolve: Lemma 3 is proved for a key generator that returns any
  valid `(F, G)` (`Instance/TpdGen.lean`).
