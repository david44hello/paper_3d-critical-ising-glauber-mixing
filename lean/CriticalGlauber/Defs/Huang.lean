-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic

/-!
# The decoupling estimate at the critical point (the cited input)

`HuangDecoupling βc` is the decoupling estimate of Huang's construction of the three-dimensional
Ising conformal field theory (Huang, Corollary 14.7 with §14.4.1, quoted as Theorem 1.2 of the
paper), for the Ising measures `isingMeasure Λ J h η` of this library with couplings in `[0, βc]`:
for all `0 < c₁ ≤ C₁` there is `K` such that, whenever `B, D ⊆ Λ`, `B` has `ℓ^∞` diameter at
most `C₁ ℓ` and `ℓ^∞` distance at least `c₁ ℓ` from `D` for some `ℓ ≥ 1`, every pair of
assignments `b, e` of positive probability satisfies
`|log (μ_{BD}(b, e) / (μ_B(b) μ_D(e)))| ≤ K`.

The theorems of this library take `HuangDecoupling βc` as an explicit hypothesis. With `βc` the
critical inverse temperature of the nearest-neighbour Ising model on `ℤ³`, it is the cited
result. The spins outside `Λ` are pinned by the boundary condition `η`, so they are pins at sites
outside `B ∪ D`, as the cited statement allows.
-/

@[expose] public section

namespace CriticalGlauber

/-- Huang's decoupling estimate (Corollary 14.7 with §14.4.1; Theorem 1.2 of the paper) for the
Ising measures on finite subsets of `ℤ³` with couplings in `[0, βc]`, any field and any boundary
condition. -/
def HuangDecoupling (βc : ℝ) : Prop :=
  ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ C₁ → ∃ K : ℝ,
    ∀ (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool),
      CouplingsBetween J βc →
      ∀ B D : Finset Site, B ⊆ Λ → D ⊆ Λ →
      ∀ ℓ : ℝ, 1 ≤ ℓ →
        (∀ x ∈ B, ∀ y ∈ B, (supDist x y : ℝ) ≤ C₁ * ℓ) →
        (∀ x ∈ B, ∀ y ∈ D, c₁ * ℓ ≤ (supDist x y : ℝ)) →
        ∀ b e : Site → Bool, 0 < jointProb (isingMeasure Λ J h η) B D b e →
          |Real.log (jointProb (isingMeasure Λ J h η) B D b e /
              (marginalProb (isingMeasure Λ J h η) B b *
                marginalProb (isingMeasure Λ J h η) D e))| ≤ K

end CriticalGlauber
