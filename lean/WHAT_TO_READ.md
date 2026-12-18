# What to read

This folder proves in Lean 4 the polynomial bounds of the paper for heat-bath Glauber dynamics of the critical Ising
model on `ℤ³`, on every set `Λ` contained in a box of side `L`: Theorem 1.1(1) (the spectral gap is at least `L^(-C)`
when `Λ` is nonempty), Theorem 1.1(2) (the modified logarithmic Sobolev constant is at least `L^(-C)`), Theorem 1.1(3)
(the mixing time from the worst initial state is at most `L^C` when `Λ` is nonempty) and Proposition 2.2 (entropy
factorization), for every boundary condition, every field and all couplings in `[0, βc]`, given Huang's decoupling
estimate (Theorem 1.2 of the paper); and Lemmas 3.1 to 3.4 with no additional external input. No theorem uses an axiom other than Lean's three standard axioms
`propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps
the claims of the paper to their theorems, or says that a claim is not formalized; its column `paper_lines` gives line
numbers in the TeX source of the paper.

## The definitions

`CriticalGlauber/Defs/Basic.lean`.

- A site is `x : Fin 3 → ℤ`. Every nearest-neighbour edge of `ℤ³` is `{x, x + e_i}` for exactly one pair `(x, i)`, and
  the couplings are `J : Site → Fin 3 → ℝ`, with `J x i` the coupling of that edge. `CouplingsBetween J β` says
  `0 ≤ J ≤ β` on every edge.
- A spin is a Boolean value, read as `+1` or `-1`. `Config Λ` is a configuration on the finite set `Λ`; a boundary
  condition `η` gives the spins outside `Λ`.
- `isingMeasure Λ J h η` is the measure `μ(σ) ∝ exp(∑ J_xy σ_x σ_y + ∑_{x ∈ Λ} h_x σ_x)`, the first sum over the
  nearest-neighbour edges that meet `Λ`, with the spins of `η` outside `Λ`. Free boundary conditions are the case
  `J = 0` across the boundary of `Λ`.
- `expect`, `variance`; `condMeasure μ A σ` is the conditional law given the spins of `σ` outside `A`, and
  `condVar μ A f σ` the conditional variance `Var_A(f)`.
- `dirichletForm μ f = ∑_{x ∈ Λ} μ[Var_x(f)]` is the Dirichlet form of heat-bath Glauber dynamics, which resamples
  each spin at rate one from its conditional law. `spectralGap μ` is the infimum of `dirichletForm μ f / variance μ f`
  over all `f` with `variance μ f ≠ 0`. When `Λ` is empty there is no such `f`, and the infimum is `0` by Lean's
  convention; the gap statements therefore assume `Λ` nonempty, as the paper does.
- `InBox Λ a L` says `Λ ⊆ ∏_i [a_i, a_i + L)`. `supDist` is the maximum distance `max_i |x_i - y_i|`.
- `DependsOn U a` says that `a` is a function of the spins on `U`. `marginalProb μ B b` is the probability that the
  spins on `B` equal `b`, and `jointProb μ B D b e` the probability that they equal `b` on `B` and `e` on `D`.

`CriticalGlauber/Defs/Entropy.lean`: `entropy μ f = μ[f log f] - μ[f] log μ[f]`; `covariance`; `condCov`; and
`dirichletPair μ f g = ∑_{x ∈ Λ} μ[Cov_x(f, g)]`, the bilinear Dirichlet form `𝓔(f, g)`. `dirichletPair_self` proves
`dirichletPair μ f f = dirichletForm μ f`.

`CriticalGlauber/Defs/Dynamics.lean`: `heatBathStep μ f = |Λ|⁻¹ ∑_{x ∈ Λ} E_x f` is one step of the chain that
resamples a uniformly chosen site, acting on functions; `heatBathSemigroup μ t f = ∑_k e^(-nt) (nt)^k / k! ·
(heatBathStep μ)^k f`, with `n = |Λ|`, is the semigroup of the continuous-time dynamics with rate one per site.
`(heatBathSemigroup μ t f)(σ)` is the mean of `f` at time `t` started from `σ`, and the total-variation distance from
`μ` at time `t` is the supremum of `|(heatBathSemigroup μ t f)(σ) - μ[f]|` over `0 ≤ f ≤ 1`.
`heatBathSemigroup_summable` proves that the series converges.

`CriticalGlauber/Defs/Huang.lean`: the hypothesis `HuangDecoupling βc` (next section).

## Taken as given

One cited result, taken as an explicit hypothesis of the theorems that use it, never as an axiom:

- **Huang, Corollary 14.7 with §14.4.1** (the decoupling estimate from the construction of the three-dimensional Ising
  conformal field theory; Theorem 1.2 of the paper), as `HuangDecoupling βc`: for all `0 < c₁ ≤ C₁` there is `K` such
  that for every Ising measure `isingMeasure Λ J h η` with couplings in `[0, βc]`, and all `B, D ⊆ Λ` with `ℓ^∞`
  diameter of `B` at most `C₁ ℓ` and `ℓ^∞` distance from `B` to `D` at least `c₁ ℓ` for some `ℓ ≥ 1`, every pair of
  assignments `b, e` of positive probability satisfies `|log(μ_BD(b, e)/(μ_B(b) μ_D(e)))| ≤ K`. The spins outside `Λ`
  are pins outside `B ∪ D`, as the cited statement allows.

In the Lean statements `βc` bounds the couplings, and criticality enters only through this hypothesis: each theorem
holds for every `βc` at which the estimate holds, in particular for the critical point, where Huang proves it.
`huangDecoupling_zero` proves that the hypothesis holds at `βc = 0`, so it is not contradictory.

## Proved

- **Theorem 1.1(1)** (`thm_1_1_1`, and `thm_1_1_1_poincare` in the form `Var_μ(f) ≤ L^C 𝓔(f, f)`, which for nonempty
  `Λ` is equivalent): given `HuangDecoupling βc`, there is `C` such that `spectralGap μ ≥ L^(-C)` for every `L ≥ 2`,
  every nonempty `Λ` contained in a box of side `L`, all couplings in `[0, βc]`, every field and every boundary
  condition.
- **Theorem 1.1(2)** (`thm_1_1_2`): given `HuangDecoupling βc`, there is `C` such that `Ent_μ(f) ≤ L^C 𝓔(f, log f)`
  for every `f > 0`, in the same generality.
- **Theorem 1.1(3)** (`thm_1_1_3`): given `HuangDecoupling βc`, there is `C` such that for every nonempty `Λ` in the
  same generality, every `t ≥ L^C`, every initial configuration `σ` and every `f` with `0 ≤ f ≤ 1`,
  `|(heatBathSemigroup μ t f)(σ) - μ[f]| ≤ 1/4`; that is, `t_mix(1/4) ≤ L^C`, uniformly in the field.
- **Proposition 2.2** (`prop_2_2`): given `HuangDecoupling βc`, there is `C` such that
  `Ent_μ(f) ≤ L^C ∑_{x ∈ Λ} μ[Ent_{μ(· | σ off x)}(f)]` for every `f ≥ 0`, in the same generality. The paper writes the
  constant as `C(2 + L)^C`, which is equivalent for `L ≥ 2`.
- **Lemma 3.1** (`lem_3_1_condExp`, `lem_3_1_maxCorr`): for a joint law `p ≥ e^(-K) p_X ⊗ p_Y` on finite sets, with
  `K ≥ 0`, `‖E[g(Y) | X]‖₂ ≤ (1 - e^(-K)) ‖g‖₂` for centred `g`, and the maximal correlation is at most `1 - e^(-K)`.
- **Lemma 3.2** (`lem_3_2`): for a probability measure with full support and `Λ ⊆ B₁ ∪ B₂`, if `κ ≥ 0` bounds the
  correlation of centred functions of the spins on `Λ ∖ B₂` and on `Λ ∖ B₁`, then
  `μ[Var_{B₁}(f)] + μ[Var_{B₂}(f)] ≥ (1 - κ) Var_μ(f)`.
- **Lemma 3.3** (`lem_3_3`): for the Ising measure on a nonempty `Λ` in the setting of Lemma 3.2,
  `gap(μ) ≥ (1 - κ) g / 2` whenever `0 ≤ g` and `g` is at most the gap of every conditional measure on `Λ ∩ B₁` and on
  `Λ ∩ B₂`. An empty block has gap `0` by the convention above, which forces `g = 0`.
- **Lemma 3.4** (`lem_3_4`): `gap(μ) ≥ e^(-12 β (n + 1))` for every nonempty finite `Λ` with `n` sites and all
  couplings in `[0, β]`, uniformly in the field and the boundary condition. The paper states it for boxes.

## Not formalized

Theorem 1.1 and Proposition 2.2 on the periodic box; Theorem 4.1 and Corollary 4.6 (the lower bound `gap ≤ C/L²`);
Theorem 5.1 (the ordered side); Remark 6.1 (Swendsen–Wang); Corollary 6.2 (infinite volume). CLAIM_MAP.tsv gives the
reasons.

## Other routes

- Theorem 1.1(1): the printed spectral proof splits boxes of side above `8` and bounds smaller boxes with Lemma 3.4.
  Lean cuts `⌈s/4⌉` layers at both ends of a longest side `s` at every scale, applies Huang's estimate at every scale
  `ℓ ≥ 1` (as Theorem 1.2 allows), and recurses down to single sites, so it does not use Lemma 3.4, which is proved
  separately. It treats every `Λ` contained in a box directly, while the printed spectral proof treats boxes and
  refers to Section 2 for other sets.
- Theorem 1.1(2) and Proposition 2.2: Lean reweights the joint law of the two separated remainders to the product of its
  marginals and bounds the entropy loss pointwise, in place of the variational argument of Section 2; the recursion
  over scales is the same as for Theorem 1.1(1).
- Theorem 1.1(3): in place of conditioning on the clock schedule, Lean applies Huang's estimate at the scale of single
  sites to control the spins of very small marginal probability after a preliminary run, bounds the equilibrium mass
  of the remaining configurations from below, uses the bound of Theorem 1.1(1) for the decay of variance under the
  remaining steps, and averages over the Poisson clock.
- Lemma 3.4: Lean follows the printed proof, with the Efron–Stein inequality for product measures proved by induction
  over the sites.
- Some statements hold with fewer hypotheses than they carry: in Lemma 3.1 the second claim does not use that `φ` is
  centred, and in Lemmas 3.2 and 3.3 the covering `Λ ⊆ B₁ ∪ B₂` is not used.

## How the release was checked

- `bash scripts/check.sh` from an empty checkout: it builds every proof, checks the hashes of the frozen statement files,
  and matches the axioms that Lean reports for each of the 13 theorems with [AUDIT.md](AUDIT.md).
- `lake comparator`, in standard mode and in `--paranoid` mode, on the 13 statements of `comparator/Challenge.lean`,
  with NanoDa 0.4.32 as an external kernel in both modes: each run ended with `Your solution is okay!`. The paranoid run
  also checked the export with Lean's paranoid mode, Lean4Lean, the bundled NanoDa, con-leche and con-ron.
- Independent kernel checks of the whole library: Lean's `leanchecker` on every module, and an export of all
  declarations checked by `leanchecker` (default and paranoid), Lean4Lean, the bundled NanoDa, con-leche and con-ron; all
  six export checker runs accepted every declaration.
