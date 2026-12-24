# What to read

This guide explains what the Lean files prove about *Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time* and where to look.

## The short version

1. All definitions that the compared theorems use are in one file, `CriticalGlauber/Definitions.lean`. Its only import is Mathlib. The theorems are in `CriticalGlauber/Paper/Main.lean`.
2. `CriticalGlauberChallenge.lean` repeats the definitions and states the seven compared theorems with open proofs. To know what is claimed, read this one file. Lean checks the rest.
3. Theorem 1.1 is proved given one printed result of T. C. Huang, Theorem 4.1 given three, Corollary 4.6 given four and Corollary 6.2 given three. `mixing_of_decoupling` takes the estimate of Theorem 1.1 as a condition on its number $\beta$. Theorem 5.1 is proved given two results of Huang, two of one earlier paper of the author and four of another one.
4. No step of the paper is a hypothesis, and there is no custom axiom.

## The inputs

The first four are printed in T. C. Huang, *Construction of the three-dimensional Ising conformal field theory*, [Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1). The numbers in Lean are those of version 1, which the paper cites.

| Lean | Version 1 | Version 2 | Content |
| --- | --- | --- | --- |
| `HuangDecoupling` | Corollary 14.7 with Section 14.4.1 | Corollary 14.10 | Theorem 1.2 of the paper: the spins in two sets at a distance comparable to the diameter of one of them are independent up to a constant factor, for couplings in $[0,\beta_c]$ that may differ from bond to bond, every field and every boundary condition |
| `PairAverageBound` | (4.20) | (3.9) | The pair correlation $G(z)$ at maximum distance $r\ge1$ is comparable to the average $A_r$ |
| `AverageRatioBound` | (7.12) | (7.1) | Power bounds for the ratios $A_r/A_L$ with exponents $1<p<q<3/2$ |
| `PlusBoundaryBound` | Theorem 14.4, upper bound | Theorem 14.8, (14.18) | The mean of a central spin with plus boundary at distance $r\ge1$ is at most a constant times $\sqrt{A_r}$ |

The other two are results of earlier papers of the author. They are proved there by hand. They are not in Lean.

| Lean | Source | Content |
| --- | --- | --- |
| `DisorderedExponents` | [Hexagon 2612.03280](https://hexagonmath.org/2612.03280), Theorem 1.1 and (1.4) | $\xi(\beta_c-t)=t^{-\nu+o(1)}$ for the correlation length, $A_r=r^{-2\Delta+o(1)}$, and $1<2\Delta<3-1/\nu<2.71$ |
| `OrderedEstimates` | [doi:10.5281/zenodo.25367927](https://doi.org/10.5281/zenodo.25367927), Lemma 2.1(b), Theorem 2.5(iv), Proposition 2.10, Theorem 1.1(i) | Four statements at $\beta_c+t$: the square of the magnetization is at most the pair correlation, the decoupling estimate holds up to a multiple of the scale $N(t)$, a lower bound for $N(t)$, and the exponent $\nu\Delta$ of the magnetization |

| Theorem | Inputs |
| --- | --- |
| `thm_1_1` | `HuangDecoupling` for $\beta_c$ |
| `mixing_of_decoupling` | `HuangDecoupling` for the number $\beta$ of the theorem. Huang's result is the case $\beta=\beta_c$, for other $\beta$ it is a condition |
| `thm_4_1` | `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound` |
| `cor_4_6` | `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, `HuangDecoupling` |
| `thm_5_1`, `thm_5_1_window` | `PairAverageBound`, `AverageRatioBound`, `DisorderedExponents`, `OrderedEstimates` |
| `cor_6_2` | `AverageRatioBound`, `PlusBoundaryBound`, `HuangDecoupling` |

None of the inputs is about dynamics. Two results that the paper cites are proved in the library. The paper's input (G2) for Theorem 4.1, Lemma 4.8 of Huang, follows from the upper bound in Theorem 14.4 of Huang, (7.12) of Huang and the inequality of Griffiths, Hurst and Sherman (`pairCorr_sub_free_le`). The uniqueness of the critical Gibbs measure, for which the paper cites Aizenman, Duminil-Copin and Sidoravicius, follows from the same two results of Huang (`exists_unique_gibbs`).

## The main theorems

| Paper | Lean |
| --- | --- |
| Theorem 1.1, (1) to (3), and Proposition 2.2 | `thm_1_1` |
| The same for couplings in $[0,\beta]$, for any $\beta$ with the decoupling estimate (not in the paper) | `mixing_of_decoupling` |
| Theorem 4.1 | `thm_4_1` |
| Corollary 4.6 | `cor_4_6` |
| Theorem 5.1 | `thm_5_1` |
| After Theorem 5.1: polynomial bounds for $0<t\le L^{-1/\nu-\varepsilon}$ | `thm_5_1_window` |
| Corollary 6.2 | `cor_6_2` |

`CLAIM_MAP.tsv` lists the numbered results of the paper with their Lean names, their inputs and their conditions.

## How the objects are defined

- **Laws.** `isingMeasure Λ J h η` is the Ising law on the finite set $\Lambda$ with a coupling `J x i` for the bond $\{x,x+e_i\}$, the field `h` and the boundary condition `η`. Coupling 0 across the boundary gives the free boundary. `torusMeasure L J h` is the law on $\mathbb{T}_L$, represented by $[0,L)^3$ with neighbours modulo $L$. In $\mathbb{T}_2$ two bonds join each pair of neighbours. Setting one of the two couplings to 0 for each pair of neighbours gives the simple graph, and Corollary 4.6 has both.
- **Dynamics in finite volume.** `heatBathSemigroup` is the semigroup of the dynamics with rate one for each site, `spectralGap` is the infimum of $\mathcal E(f,f)/\mathrm{Var}(f)$, and `MixingBounds μ A` collects the four bounds with the constant $A$. The mixing time is stated as: for every time $t\ge A$ and every start the total variation distance is at most $1/4$.
- **Critical model.** `criticalCoupling` is the infimum of the couplings at which the spontaneous magnetization is positive. `pairCorr` is the limit of the pair correlations over free cubes, `cubeAverage r` is $A_r=r^{-3}\sum_{|z|\le r}G(z)$, and `correlationLength` is the inverse of the exponential rate of decay along an axis, used for $0<\beta<\beta_c$.
- **The scale $N(t)$.** `excessScale δ β` is the first distance $n\ge1$ at which $G_\beta(z)-G_{\beta_c}(z)\ge\delta A_n$ for some $z$ with $|z|=n$. Theorem 5.1 holds for every tolerance $0<\delta\le\delta_0$ with some $\delta_0>0$.
- **The exponent $\nu$.** The paper writes $\nu=1/(3-E)$, where $E$ is the least positive even scaling dimension. Lean has no such dimension. There $\nu$ is the exponent of the correlation length below $\beta_c$.
- **Dynamics on $\mathbb{Z}^3$.** `latticeDynamics β t F ξ` is the limit of the dynamics in the cubes $Q_n$ with the spins outside frozen at their initial values. Corollary 6.2 says for continuous $F$ at $\beta_c$ that this limit exists uniformly in the start and in bounded times $t\ge0$, that it is a semigroup, what its generator is on functions of finitely many spins, and that at each time it is the mean under a law on the configurations.
- **The exponent $b$.** `FactorizationExponent η` says for the critical model without a field that the entropy factorization in the cubes $Q_r$, $r\ge2$, has a constant of at most a multiple of $r^\eta$, for every boundary condition. As in the paper $b=p/(2\eta)$, where $p>1$ is the lower exponent in `AverageRatioBound`, for every such $\eta>0$, and Corollary 6.2 says that there is one.

## Where the Lean proof differs from the paper

1. **Theorem 1.1.** One recursion over scales (`Mix/Recursion`) covers regions, the periodic box and Theorem 5.1. It works with the probabilities of partial configurations, and the gap comes from the same recursion for the variance. The second proof of the gap in Section 3 is not needed. Its Lemmas 3.1 to 3.4 are in `Paper/Lemmas`.
2. **Theorem 4.1.** The argument is that of the paper: two separated cubes, light cone, detectability and a Chebyshev polynomial (`Gap/Upper`). But Lemma 4.8 of Huang is not an input. It is proved from two results of Huang, the upper bound in Theorem 14.4 and (7.12).
3. **Corollary 4.6.** The comparison with a free cube is that of the paper, with a product colouring with 27 colours in place of a greedy one.
4. **Corollary 6.2.** There is no graphical construction and no coupling. In a cube the dynamics is the exponential of a bounded operator on the continuous functions, and on $\mathbb{Z}^3$ it is the limit. The comparison with the cubes with plus and minus spins outside is an inequality between products of single-site means (`Infinite/OrderCompare`). The mixing time in the cube comes from the entropy factorization with Pinsker's inequality (`Infinite/Sharp`).

## What is not here

- Remark 2.3, the logarithmic Sobolev inequality for bounded fields. Remark 3.5 with the mixing time that is uniform in strong fields. Mixing times at other levels than $1/4$, and the chain in discrete time.
- Lemma 2.1 and Lemmas 4.2 to 4.4 as separate statements. Their content is in `Mix/Cut`, `Gap/Pair`, `Gap/Upper` and `Gap/Detect`. Remark 4.5.
- The bound for $t=L^{-a}$ with $0<a<1/\nu$ after Theorem 5.1. Lean has the bound of the theorem for each $t$.
- Remark 6.1 on the Swendsen–Wang dynamics, which needs a comparison theorem of Ullrich.
- The results of others in the introduction, and the meaning of $3-1/\nu$ as a scaling dimension.

## Where the steps of the proof are

| Paper | Folder or file in `CriticalGlauber` | What stands there |
| --- | --- | --- |
| Section 2 | `Mix`, `Torus`, `Proofs` | separated blocks, the recursion, the periodic box in charts, entropy, mixing from the worst start |
| Section 3 | `Paper/Lemmas`, `Proofs` | Lemmas 3.1 to 3.4 |
| Section 4 | `Gap` | the two theorems on the spectral gap |
| Section 5 | `Ordered`, `Paper/Theorem51` | the scale $N(t)$ and its exponent |
| Section 6.2 | `Infinite`, `Paper/Corollary62` | the dynamics on $\mathbb{Z}^3$ and its rate |
| | `Ising`, `Bridge` | correlation inequalities, infinite-volume correlations, plus means and Gibbs measures of the Ising model |

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
