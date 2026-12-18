# Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 18, 2026 UTC; This version: December 18, 2026 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25376340](https://doi.org/10.5281/zenodo.25376340) · [Zenodo (`v1`): 10.5281/zenodo.25374729](https://doi.org/10.5281/zenodo.25374729) · [latest version: 10.5281/zenodo.25374728](https://doi.org/10.5281/zenodo.25374728)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v2/lean

[Read the v2 paper](paper/3d_critical_ising_glauber_mixing_v2.pdf) · [v2 LaTeX source](paper/3d_critical_ising_glauber_mixing_v2.tex)

## Abstract

We prove that single-site heat-bath Glauber dynamics for the nearest-neighbour ferromagnetic Ising model on the cubic lattice ℤ³, run exactly at the critical temperature, mixes in a time polynomial in the side length L of the box. The bound holds for every boundary condition, for periodic boxes, and for arbitrary site-dependent external fields, and it comes with polynomial bounds on the inverse spectral gap and on the inverse modified logarithmic Sobolev constant. This answers, in three dimensions, a question of Lubetzky and Sly, who proved the two-dimensional case and asked for an upper bound on the inverse gap of the critical Ising model in dimensions d ≥ 3. To our knowledge, no polynomial upper bound for Glauber dynamics at the critical temperature was previously known in three dimensions. The critical input for the upper bounds, used as a black box, is a decoupling estimate from Huang's recent construction of the three-dimensional Ising conformal field theory. We also show that at criticality, in zero field with all couplings equal to β_c, the spectral gap is at most C/L² on free cubes of odd side L and on periodic boxes of side L, so the relaxation time there lies between cL² and L^C; and, building on the author's recent work on the ordered phase, that on the ordered side β = β_c + t the upper bounds persist with an extra factor exp[C(L/N(t))²], where N(t) = t^(−ν+o(1)) and ν is the correlation-length exponent of the disordered phase. Finally, in zero field, the infinite-volume critical dynamics on ℤ³ relaxes polynomially fast from every initial configuration. Selected results of this paper are formalized in Lean.

## Lean 4 Formalization

Core results of this paper are formalized in [`lean/`](lean/) in Lean 4 (13 compared statements, zero custom axioms; checked with `lake comparator` against [`comparator/`](comparator/) using `nanoda 0.4.32`): Theorem 1.1(1)–(3) and Proposition 2.2 for every nonempty Λ contained in a box, from Lean's three standard axioms and Huang's Corollary 14.7 (Theorem 1.2), taken as a hypothesis; and Lemmas 3.1–3.4 from Lean's three standard axioms. Not formalized: periodic boxes, Theorem 4.1, Corollary 4.6, Theorem 5.1, and Corollary 6.2. See [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
