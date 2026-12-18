-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Heat-bath Glauber dynamics in continuous time

Heat-bath Glauber dynamics on `Λ` resamples, at rate one per site, the spin at `x` from its
conditional law given the other spins. Equivalently, a single clock of rate `n = |Λ|` rings and
each ring resamples one uniformly chosen site.

* `heatBathStep μ f` is one step of the uniform-site chain acting on functions:
  `(heatBathStep μ f)(σ) = n⁻¹ ∑_{x ∈ Λ} E_x f(σ)`, where `E_x f(σ)` is the mean of `f` under the
  conditional law of `μ` given the spins of `σ` off `x`.
* `heatBathSemigroup μ t f` is the semigroup `P_t f = e^{t 𝓛} f` of the continuous-time dynamics,
  written as the Poisson average `P_t f = ∑_k e^{-nt} (nt)^k / k! · (heatBathStep μ)^k f`.
  `(P_t f)(σ)` is the mean of `f` at time `t` started from `σ`; the total-variation distance from
  `μ` at time `t` started from `σ` is the supremum of `|(P_t f)(σ) - μ[f]|` over `0 ≤ f ≤ 1`.
-/

@[expose] public section

namespace CriticalGlauber

variable {Λ : Finset Site}

/-- One step of the uniform-site heat-bath chain acting on functions:
`(heatBathStep μ f)(σ) = |Λ|⁻¹ ∑_{x ∈ Λ} E_μ[f | σ off x]`. -/
noncomputable def heatBathStep (μ : Config Λ → ℝ) (f : Config Λ → ℝ) (σ : Config Λ) : ℝ :=
  (∑ x ∈ Λ, expect (condMeasure μ {x} σ) f) / (Λ.card : ℝ)

/-- The heat-bath Glauber semigroup at time `t` (rate one per site):
`P_t f = ∑_k e^{-nt} (nt)^k / k! · (heatBathStep μ)^k f` with `n = |Λ|`. -/
noncomputable def heatBathSemigroup (μ : Config Λ → ℝ) (t : ℝ) (f : Config Λ → ℝ)
    (σ : Config Λ) : ℝ :=
  ∑' k : ℕ, Real.exp (-((Λ.card : ℝ) * t)) * ((Λ.card : ℝ) * t) ^ k / (k.factorial : ℝ) *
    (heatBathStep μ)^[k] f σ

end CriticalGlauber
