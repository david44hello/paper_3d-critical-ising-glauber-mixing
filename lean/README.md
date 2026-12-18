# Lean proofs: polynomial mixing of critical Ising Glauber dynamics on ℤ³

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-critical-ising-glauber-mixing).

Lean 4 proves, with Lean's three standard axioms and Huang's decoupling estimate (Corollary 14.7 of the construction of
the three-dimensional Ising conformal field theory, Theorem 1.2 of the paper), taken as an explicit hypothesis:

- **Theorem 1.1** for every nonempty set `Λ` contained in a box of side `L`, every boundary condition, every field and all
  couplings in `[0, βc]`: (1) the spectral gap of heat-bath Glauber dynamics is at least `L^(-C)`; (2) the modified
  logarithmic Sobolev constant is at least `L^(-C)`; (3) the total-variation mixing time from the worst initial state is
  at most `L^C`.
- **Proposition 2.2**, the entropy factorization, in the same generality.

With no external input beyond their stated hypotheses, it proves **Lemmas 3.1 to 3.4**: the Doeblin bound on maximal correlation, the two-block spectral
bound, the block comparison and the field-uniform bound for small volumes.

The periodic box, the lower bound of Theorem 4.1 and Corollary 4.6, Theorem 5.1 and Corollary 6.2 are not formalized.
What is proved, what each result assumes, and the definitions: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and
   compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 13 distinct declarations across 13 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
