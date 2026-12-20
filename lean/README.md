# Conditional polynomial mixing of 3D Ising Glauber dynamics on finite box subsets

The [single compared theorem](RegistryChallenge.lean) proves the finite-subset conclusions of [Theorem 1.1(1)–(3)](https://doi.org/10.5281/zenodo.25374728) (public `v2` TeX lines 110–121) for heat-bath Glauber dynamics of the nearest-neighbour ferromagnetic Ising model on finite subsets `Λ` of boxes of side `L ≥ 2` in `ℤ³`, conditional on the explicit `HuangDecoupling βc` hypothesis ([Huang, Corollary 14.7 and §14.4.1](https://hexagonmath.org/2612.02399v1), `hexagon:2612.02399v1`, restated as Theorem 1.2, v2 TeX lines 123–135), in Lean `v4.35.0`. Preserving three separate real existential exponents `C` (without positivity predicates, each chosen before `L` and the system), it establishes uniformly over all couplings `0 ≤ J ≤ βc`, every field `h`, and every boundary assignment `η`: (1) spectral gap `≥ L^(-C)` for nonempty `Λ`; (2) modified log-Sobolev inequality `Ent_μ(f) ≤ L^C 𝓔(f, log f)` for `f > 0` on every finite `Λ` (allowing empty `Λ`); and (3) worst-start continuous-time total-variation mixing `|(P_t f)(σ) - μ[f]| ≤ 1/4` for nonempty `Λ`, every `t ≥ L^C`, every `0 ≤ f ≤ 1`, and every starting state `σ`.

The [statement](RegistryChallenge.lean) imports only six Mathlib modules, introduces zero top-level custom definitions (26 explicit theorem-local `let` bindings) and zero custom interface structures, and contains one intentional comparison placeholder. The [proof](RegistrySolution.lean) imports the same six Mathlib modules publicly and privately imports only `CriticalGlauber.Proofs.Poincare`, `CriticalGlauber.Proofs.Entropy`, and `CriticalGlauber.Proofs.Mixing`, with zero open proofs, zero warnings in `RegistrySolution`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [guide](WHAT_TO_READ.md) explains the model definitions, external hypothesis specialization, proof architecture, and verification checks, and links the [4 mapped declarations](CLAIM_MAP.tsv). Periodic boxes (torus), Theorem 4.1, Corollary 4.6, Theorem 5.1, Remark 6.1, Corollary 6.2, and any proof of Huang's decoupling estimate remain outside this comparison.

## How to verify

Install Lean through elan, Git, Bash, Python 3, and GNU coreutils. From this directory run

```bash
bash scripts/check.sh
```

The first run downloads pinned Mathlib artifacts if not already cached. The independent statement module (`RegistryChallenge.lean`) has one intentional comparison placeholder warning; `RegistrySolution` compiles with zero warnings and zero open proofs; and the unchanged public `v2` library `CriticalGlauber` retains two inherited unused-variable linter warnings (`CriticalGlauber/Proofs/Doeblin.lean` and `CriticalGlauber/Proofs/TwoBlock.lean`). The command checks frozen hashes, scans all Lean files, builds all targets, and verifies axiom dependencies for all 4 mapped declarations, ending with

```text
PASS Build, source scan and mapped declaration audit.
```

Use `lake comparator` (and `lake comparator --paranoid`) in this directory to compare `RegistrySolution` against `RegistryChallenge`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
