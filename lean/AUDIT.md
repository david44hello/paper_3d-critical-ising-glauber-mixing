# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CriticalGlauber.dirichletPair_self` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.heatBathSemigroup_summable` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.huangDecoupling_zero` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_1_condExp` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_1_maxCorr` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.prop_2_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_1_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_1_1_1_poincare` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_1_1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_1_1_3` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
