# Notes on scope

## Results of others and of earlier papers

- Four printed results of T. C. Huang, *Construction of the three-dimensional Ising conformal field theory* (Hexagon 2612.02399v1), are hypotheses: `HuangDecoupling`, `PairAverageBound`, `AverageRatioBound` and `PlusBoundaryBound`. Two more hypotheses, `DisorderedExponents` and `OrderedEstimates`, collect results of two earlier papers of the author, and only Theorem 5.1 and `thm_5_1_window` use them. All are ordinary hypotheses of the theorems, so the axiom report does not show them. [WHAT_TO_READ.md](WHAT_TO_READ.md) gives the place of each one.
- They are stated for the objects of this library: the finite Ising laws, the pair correlation as a limit over free cubes, and the critical coupling as defined here. Their only parameters are the exponents $p$, $q$, $\nu$ and $\Delta$. The hypotheses determine $\nu$ and $\Delta$, and $p$ and $q$ may be any two exponents for which (7.12) of Huang holds. Only in `mixing_of_decoupling` the decoupling estimate is assumed for an arbitrary number $\beta$ in place of $\beta_c$.
- The library declares no axiom. No step of the paper is a hypothesis.

## Conditions and conventions

- **Distances** are maximum distances. $Q_r$ is the cube $[-r,r]^3$.
- **Theorem 1.1** holds for $L\ge2$ and nonempty sets. One constant $C$ serves all four bounds, all regions and the periodic boxes. It is chosen before $L$, the set, the couplings, the field and the boundary condition.
- **`mixing_of_decoupling`** has the conditions of Theorem 1.1. The theorem of the earlier version also allowed the empty set in the modified logarithmic Sobolev inequality. There both sides are 0.
- **Theorem 5.1.** The constant $C$ is the same for all tolerances $0<\delta\le\delta_0$. The bound for $t$ below which the statement holds may depend on $\delta$. The first clause says that for small $t>0$ the scale $N(t)$ is at least 1.
- **`thm_5_1_window`.** The constant $C$ does not depend on $\varepsilon$. The bound for $L$ from which on the statement holds may depend on it.
- **Corollary 6.2.** The constant depends on $\eta$ but not on $S$, $t$, $F$ or the start. The bound for the covariance is stated for functions with values in $[-M,M]$.

## Lean's default values

- `limUnder` has an arbitrary value if there is no limit. It occurs in `pairCorr`, `correlationLength` and `latticeDynamics`. The library proves that the first limit exists for $\beta\ge0$ (`tendsto_pairCorr`) and the second one for $\beta>0$ (`tendsto_correlationLength`). Corollary 6.2 says that the third one exists for every continuous function.
- `criticalCoupling` is an infimum, and the infimum of the empty set is 0. `AverageRatioBound` implies that it is positive, a clause of Theorem 4.1. So the set in its definition is not empty.
- `excessScale` is the least element of a set of natural numbers, and 0 if this set is empty. The first clause of Theorem 5.1 excludes this.
- `spectralGap` is an infimum over the functions with positive variance. For a law with positive weights on a nonempty set there are such functions.
- The series in `heatBathSemigroup` converges for every law, time and function (`heatBathSemigroup_summable`).
- `cubeAverage` divides by $r^3$, and the inputs use it for $r\ge1$.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
