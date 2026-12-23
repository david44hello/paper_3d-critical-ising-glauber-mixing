# Lean 4 formalization: Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing).

The model is the nearest-neighbour Ising model on $\mathbb{Z}^3$, $\beta_c$ is its critical coupling, and the dynamics is the heat-bath dynamics with rate one for each site. The folder proves the main results of the paper.

- **Theorem 1.1** (`thm_1_1`). There is $C$ such that for every $L\ge2$ the inverse spectral gap, the inverse modified logarithmic Sobolev constant, the constant of the entropy factorization (Proposition 2.2) and the mixing time (distance $1/4$) from the worst start are at most $L^C$. This holds in every nonempty subset of a box of side $L$ and in the periodic box $\mathbb{T}_L$, for all couplings between $0$ and $\beta_c$, every field and every boundary condition. `mixing_of_decoupling` is the same theorem for couplings between $0$ and $\beta$, for every number $\beta$ for which the decoupling estimate is given. Huang proved it for $\beta_c$, for other $\beta$ it is a condition.
- **Theorem 4.1** (`thm_4_1`). In the cube $Q_R$ with free boundary, without a field and with all couplings equal to $\beta_c$, the spectral gap is at most $C/R^2$ for all $R\ge1$. The theorem also says that $\beta_c>0$.
- **Corollary 4.6** (`cor_4_6`). The same in the periodic box: the spectral gap is at most $C/L^2$ for all $L\ge1$.
- **Theorem 5.1** (`thm_5_1`, `thm_5_1_window`). For couplings up to $\beta_c+t$ with small $t>0$ the bounds of Theorem 1.1 hold with $C(2+L)^C\exp[C(L/N(t))^2]$, and $N(t)=t^{-\nu+o(1)}$. Here $N(t)$ is the first distance at which the pair correlation at $\beta_c+t$ exceeds the critical one by a small fixed fraction of $A_n$ (see the guide), and $\nu$ is the exponent of the correlation length below $\beta_c$. So for every $\varepsilon>0$ they are polynomial in $L$ for $0<t\le L^{-1/\nu-\varepsilon}$ and large $L$.
- **Corollary 6.2** (`cor_6_2`). Without a field there is exactly one critical Gibbs measure $\mu$ on $\mathbb{Z}^3$, and the dynamics on $\mathbb{Z}^3$ exists and is reversible for it. There are $b=p/(2\eta)>0$ and $C$ (the guide defines $p$ and $\eta$) such that from every start the law of the spins in a finite nonempty set $S$ is at time $t\ge2$ within $C|S|(\log t/t)^b$ of $\mu$ in total variation, and $0\le\mathrm{Cov}_\mu(f,P_tf)\le C\|f\|_\infty^2|S|^2(\log t/t)^{2b}$ for every function $f$ of the spins in $S$.

**What is assumed.** Printed results on the equilibrium model are hypotheses of the theorems that need them: four results of T. C. Huang ([Hexagon 2612.02399v1](https://hexagonmath.org/2612.02399v1)), and for Theorem 5.1 results of two earlier papers of the author, which are proved there by hand and not in Lean. None of them is about dynamics. [WHAT_TO_READ.md](WHAT_TO_READ.md) lists them with their places and says which theorem uses which. No step of the paper itself is assumed, and no axiom is added.

All proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The one file with open proofs is `CriticalGlauberChallenge.lean`. It states the seven compared theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line must be `PASS Build, source scan and mapped declaration audit.` The script scans the sources, builds the library and `CriticalGlauberSolution`, and compares the axiom reports of the declarations in `CLAIM_MAP.tsv` with `AUDIT.md`. It does not build `CriticalGlauberChallenge`. The comparator checks that file separately:

```bash
lake comparator --config=comparator.json
```

The library depends on Mathlib only.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
