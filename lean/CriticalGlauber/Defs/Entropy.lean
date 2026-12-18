-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic

/-!
# Entropy and the bilinear Dirichlet form

* `entropy μ f = μ[f log f] - μ[f] log μ[f]` is the entropy `Ent_μ(f)` of a positive function.
* `covariance μ f g` is the covariance of `f` and `g` under the weights `μ`, and
  `condCov μ A f g σ` is the conditional covariance given the spins of `σ` outside `A`.
* `dirichletPair μ f g = ∑_{x ∈ Λ} μ[Cov_x(f, g)]` is the Dirichlet form `𝓔(f, g)` of heat-bath
  Glauber dynamics; `dirichletPair μ f f = dirichletForm μ f`. The modified logarithmic Sobolev
  inequality with constant `ρ` reads `ρ Ent_μ(f) ≤ 𝓔(f, log f)` for every `f > 0`.
-/

@[expose] public section

namespace CriticalGlauber

section Generic

variable {Ω : Type*} [Fintype Ω]

/-- The entropy `Ent_μ(f) = μ[f log f] - μ[f] log μ[f]`. -/
noncomputable def entropy (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  expect μ (fun ω => f ω * Real.log (f ω)) - expect μ f * Real.log (expect μ f)

/-- The covariance of `f` and `g` under the weights `μ`. -/
def covariance (μ : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expect μ fun ω => (f ω - expect μ f) * (g ω - expect μ g)

end Generic

variable {Λ : Finset Site}

/-- The conditional covariance `Cov_A(f, g) = Cov_μ(f, g | σ_{Λ ∖ A})`, evaluated at `σ`. -/
noncomputable def condCov (μ : Config Λ → ℝ) (A : Finset Site) (f g : Config Λ → ℝ)
    (σ : Config Λ) : ℝ :=
  covariance (condMeasure μ A σ) f g

/-- The heat-bath Dirichlet form `𝓔(f, g) = ∑_{x ∈ Λ} μ[Cov_x(f, g)]`. -/
noncomputable def dirichletPair (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) : ℝ :=
  ∑ x ∈ Λ, expect μ (condCov μ {x} f g)

end CriticalGlauber
