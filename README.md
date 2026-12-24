# Glauber Dynamics for the Critical 3D Ising Model Mixes in Polynomial Time

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/TYGIT.RZRNK  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25568056  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25374728  
**Hexagon Math:** https://hexagonmath.org/2612.04548

## Abstract

We prove that single-site heat-bath Glauber dynamics for the nearest-neighbour ferromagnetic Ising model on the cubic lattice ℤ³, run exactly at the critical temperature, mixes in a time polynomial in the side length L of the box. The bound holds for every boundary condition, for periodic boxes, and for arbitrary site-dependent external fields, and it comes with polynomial bounds on the inverse spectral gap and on the inverse modified logarithmic Sobolev constant. This answers, in three dimensions, a question of Lubetzky and Sly, who proved the two-dimensional case and asked for an upper bound on the inverse gap of the critical Ising model in dimensions d ≥ 3. To our knowledge, no polynomial upper bound for Glauber dynamics at the critical temperature was previously known in three dimensions. The critical input for the upper bounds, used as a black box, is a decoupling estimate from Huang's recent construction of the three-dimensional Ising conformal field theory. We also show that at criticality, in zero field with all couplings equal to β_c, the spectral gap is at most C/L² on free cubes of odd side L and on periodic boxes of side L, so the relaxation time there lies between cL² and L^C; and, building on the author's recent work on the ordered phase, that on the ordered side β = β_c + t the upper bounds persist with an extra factor exp[C(L/N(t))²], where N(t) = t^(−ν+o(1)) and ν is the correlation-length exponent of the disordered phase. Finally, in zero field, the infinite-volume critical dynamics on ℤ³ relaxes polynomially fast from every initial configuration.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1.1, 4.1 and 5.1, Proposition 2.2, Corollaries 4.6 and 6.2 (for nonempty S), and the polynomial bounds for 0 < t ≤ L^(-1/ν-ε) after Theorem 5.1 are proved in Lean, with no step of this paper assumed. They are proved from results on the equilibrium model, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Four are results of T. C. Huang, "Construction of the three-dimensional Ising conformal field theory" (Hexagon 2612.02399v1): Corollary 14.7, (4.20), (7.12) and the upper bound in Theorem 14.4. Theorem 1.1 and Proposition 2.2 need only the first, Theorem 4.1 the other three, Corollary 4.6 all four, and Corollary 6.2 all but (4.20). Theorem 5.1 and the bounds after it need (4.20), (7.12), Lemma 2.1(b), Theorem 2.5(iv), Proposition 2.10 and Theorem 1.1(i) of an earlier paper of the author (doi:10.5281/zenodo.25367927), and Theorem 1.1 and (1.4) of another one (Hexagon 2612.03280). In Lean ν is the exponent of the correlation length as β ↑ β_c; that 3 - 1/ν is a scaling dimension is not formalized. Lemmas 3.1–3.4 are proved in Lean without inputs. Not formalized: the second proof of the gap bound in Section 3, the mixing time at levels other than 1/4, the dynamics in discrete time, Remarks 2.3, 3.5, 4.5 and 6.1, the bound along t = L^(-a) after Theorem 5.1, and Lemmas 2.1 and 4.2–4.4 as stated.

Theorem numbers as in version 4 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000127&version=2

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-critical-ising-glauber-mixing/

## Contents

- `paper/3d_critical_ising_glauber_mixing_v4.pdf`: the paper (v4, 13 pages).
- `paper/3d_critical_ising_glauber_mixing_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:31:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 04:18:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981394** (`2026-12-24 04:56:01 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
