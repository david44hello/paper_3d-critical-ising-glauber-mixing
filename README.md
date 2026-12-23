# Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/TYGIT.RZRNK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550685  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25374728  
**Preprint (Hexagon):** https://hexagonmath.org/2612.04548

[Read the paper](paper/3d_critical_ising_glauber_mixing_v3.pdf) · [LaTeX source](paper/3d_critical_ising_glauber_mixing_v3.tex)

## Abstract

We prove that single-site heat-bath Glauber dynamics for the nearest-neighbour ferromagnetic Ising model on the cubic lattice ℤ³, run exactly at the critical temperature, mixes in a time polynomial in the side length L of the box. The bound holds for every boundary condition, for periodic boxes, and for arbitrary site-dependent external fields, and it comes with polynomial bounds on the inverse spectral gap and on the inverse modified logarithmic Sobolev constant. This answers, in three dimensions, a question of Lubetzky and Sly, who proved the two-dimensional case and asked for an upper bound on the inverse gap of the critical Ising model in dimensions d ≥ 3. To our knowledge, no polynomial upper bound for Glauber dynamics at the critical temperature was previously known in three dimensions. The critical input for the upper bounds, used as a black box, is a decoupling estimate from Huang's recent construction of the three-dimensional Ising conformal field theory. We also show that at criticality, in zero field with all couplings equal to β_c, the spectral gap is at most C/L² on free cubes of odd side L and on periodic boxes of side L, so the relaxation time there lies between cL² and L^C; and, building on the author's recent work on the ordered phase, that on the ordered side β = β_c + t the upper bounds persist with an extra factor exp[C(L/N(t))²], where N(t) = t^(−ν+o(1)) and ν is the correlation-length exponent of the disordered phase. Finally, in zero field, the infinite-volume critical dynamics on ℤ³ relaxes polynomially fast from every initial configuration.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-20-000127` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000127&version=1 registers 1 selected statement, Theorem 1.1 for regions in a box from the same estimate of Huang, on tag https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/v2.01/lean ). 8 of 13 checked statements are proved unconditionally (Lemmas 3.1–3.4, with Lemma 3.1 in two parts, two facts about the dynamics as defined in Lean, and a check that Huang's estimate holds at zero coupling), and 5 (Theorem 1.1, with its Part 1 in two forms, and Proposition 2.2, all for regions contained in a box) are proved from the decoupling estimate of Theorem 1.2, cited from Huang, Hexagon 2612.02399v1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorem 1.1 and Proposition 2.2 for periodic boxes, Theorems 4.1 and 5.1, Corollaries 4.6 and 6.2, Remark 6.1, and the lemmas of Sections 2 and 4 are not formalized as stated.

## License

- **Manuscript and LaTeX source (`paper/`):** Copyright © 2026 Dave Goel. All rights reserved.
- **Lean 4 formalization (`lean/`, `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:31:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
