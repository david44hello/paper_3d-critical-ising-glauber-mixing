# Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time

What is in this repository:

- [`lean/`](lean/README.md): Lean 4 proofs of the main results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25374728](https://doi.org/10.5281/zenodo.25374728)): Theorem 1.1 with the periodic boxes and Proposition 2.2, Theorem 4.1, Corollary 4.6, Theorem 5.1 and Corollary 6.2. The hypotheses are printed results on the equilibrium model: four of T. C. Huang, and for Theorem 5.1 also results of two earlier papers of the author. Each theorem names the ones that it uses. No step of the paper is assumed.

**The theorem of the earlier version** (tag v2.01), `CriticalIsingMixing.critical_3d_ising_glauber_mixing`, has three bounds for subsets of a box, for any number $\beta_c$ for which the decoupling estimate is given. `CriticalGlauber.mixing_of_decoupling` takes its place. It has the same hypothesis, one constant for all bounds, and also the entropy factorization and the periodic boxes. `CriticalGlauber.thm_1_1` is its case for the critical coupling of the model.

Copyright (C) Dave Goel 2026–now. The files in `lean/` are licensed under the Apache License 2.0; see `LICENSE`.
