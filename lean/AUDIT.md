# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 9.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `CriticalGlauber.cor_4_6` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.cor_6_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.exists_unique_gibbs` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.gap_upper` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.heatBathSemigroup_summable` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_1_condExp` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_1_maxCorr` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_2` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_3` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.lem_3_4` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.mixing_of_decoupling` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.pairCorr_sub_free_le` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.tendsto_correlationLength` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.tendsto_pairCorr` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_4_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_5_1` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `CriticalGlauber.thm_5_1_window` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
