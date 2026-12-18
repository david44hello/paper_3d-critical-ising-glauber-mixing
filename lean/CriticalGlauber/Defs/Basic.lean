-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The Ising model on finite subsets of `ℤ³` and its heat-bath Glauber dynamics

* `Site = Fin 3 → ℤ` is a site of the cubic lattice; `unitVec i` is the unit vector `e_i`.
* Every nearest-neighbour edge of `ℤ³` is `{x, x + e_i}` for exactly one pair `(x, i)`; the
  couplings are `J : Site → Fin 3 → ℝ`, with `J x i` the coupling of that edge.
* A spin is a Boolean value, read as `+1` (`true`) or `-1` (`false`) by `spin`.
* `Config Λ` is a spin configuration on the finite set `Λ`. A boundary condition `η` gives the
  spins outside `Λ` (its values on `Λ` are ignored); `extend σ η` is the full configuration.
* `isingMeasure Λ J h η` is the Ising measure `μ^η_{Λ,J,h}` of the paper:
  `μ(σ) ∝ exp(∑_{{x,y} ⊆ Λ} J_xy σ_x σ_y + ∑_{x ∈ Λ, y ∉ Λ} J_xy σ_x η_y + ∑_{x ∈ Λ} h_x σ_x)`,
  the sums running over nearest-neighbour edges. Edges with both endpoints outside `Λ` are left
  out (they would only contribute a constant factor).
* For a weight function `μ` on a finite type, `expect μ f = ∑ μ f` and `variance μ f` are the
  mean and variance. `condMeasure μ A σ` is the conditional law of `μ` given the spins of `σ`
  outside `A`, and `condVar μ A f σ` is the conditional variance `Var_A(f)` at `σ`.
* `dirichletForm μ f = ∑_{x ∈ Λ} μ[Var_x(f)]` is the Dirichlet form of heat-bath Glauber
  dynamics, and `spectralGap μ` is its spectral gap: the infimum of `𝓔(f, f) / Var_μ(f)` over
  all `f` with `Var_μ(f) ≠ 0`.
* `supDist x y` is the `ℓ^∞` distance `max_i |x_i - y_i|`.
* `marginalProb μ B b` is the probability that the spins on `B` equal `b`, and
  `jointProb μ B D b e` the probability that they equal `b` on `B` and `e` on `D`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

/-- A site of the cubic lattice `ℤ³`. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The unit vector `e_i` of `ℤ³`. -/
def unitVec (i : Fin 3) : Site := Pi.single i 1

/-- The spin `±1` of a Boolean value: `true ↦ +1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The `ℓ^∞` distance `max_i |x_i - y_i|` between two sites. -/
def supDist (x y : Site) : ℕ := Finset.univ.sup fun i : Fin 3 => (x i - y i).natAbs

/-- `Λ` lies in the box `∏_i [a_i, a_i + L)` of side `L`. -/
def InBox (Λ : Finset Site) (a : Site) (L : ℕ) : Prop :=
  ∀ x ∈ Λ, ∀ i : Fin 3, a i ≤ x i ∧ x i < a i + L

/-- Nearest-neighbour couplings: `J x i` is the coupling of the edge `{x, x + e_i}`. -/
abbrev Couplings : Type := Site → Fin 3 → ℝ

/-- Every coupling lies in `[0, β]`. -/
def CouplingsBetween (J : Couplings) (β : ℝ) : Prop := ∀ (x : Site) (i : Fin 3), 0 ≤ J x i ∧ J x i ≤ β

/-- Spin configurations on a finite set `Λ` of sites. -/
abbrev Config (Λ : Finset Site) : Type := Λ → Bool

/-- The full configuration equal to `σ` on `Λ` and to the boundary condition `η` off `Λ`. -/
def extend {Λ : Finset Site} (σ : Config Λ) (η : Site → Bool) : Site → Bool :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else η x

/-- The base points `x` of the edges `{x, x + e_i}` in direction `i` that meet `Λ`. -/
def edgeBases (Λ : Finset Site) (i : Fin 3) : Finset Site :=
  Λ ∪ Λ.image fun y => y - unitVec i

/-- The exponent of the Ising weight: the sum of `J_xy σ_x σ_y` over the edges meeting `Λ`
(with the boundary condition `η` off `Λ`) plus `∑_{x ∈ Λ} h_x σ_x`. -/
def isingEnergy (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  (∑ i : Fin 3, ∑ x ∈ edgeBases Λ i,
      J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))) +
    ∑ x ∈ Λ, h x * spin (extend σ η x)

/-- The unnormalized Ising weight `exp(isingEnergy)`. -/
noncomputable def isingWeight (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  Real.exp (isingEnergy Λ J h η σ)

/-- The Ising measure `μ^η_{Λ,J,h}` on configurations of `Λ`. -/
noncomputable def isingMeasure (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  isingWeight Λ J h η σ / ∑ τ : Config Λ, isingWeight Λ J h η τ

section Generic

variable {Ω : Type*} [Fintype Ω]

/-- The mean `∑_ω μ(ω) f(ω)` of `f` under the weights `μ`. -/
def expect (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- The variance of `f` under the weights `μ`. -/
def variance (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := expect μ fun ω => (f ω - expect μ f) ^ 2

end Generic

variable {Λ : Finset Site}

/-- The configurations that agree with `σ` at every site of `Λ` outside `A`. -/
def fiber (A : Finset Site) (σ : Config Λ) : Finset (Config Λ) :=
  Finset.univ.filter fun τ => ∀ x : Λ, (x : Site) ∉ A → τ x = σ x

/-- The conditional law of `μ` given the spins of `σ` at the sites of `Λ` outside `A`. -/
noncomputable def condMeasure (μ : Config Λ → ℝ) (A : Finset Site) (σ : Config Λ) (τ : Config Λ) : ℝ :=
  if τ ∈ fiber A σ then μ τ / ∑ ρ ∈ fiber A σ, μ ρ else 0

/-- The conditional variance `Var_A(f) = Var_μ(f | σ_{Λ ∖ A})`, evaluated at `σ`. -/
noncomputable def condVar (μ : Config Λ → ℝ) (A : Finset Site) (f : Config Λ → ℝ) (σ : Config Λ) : ℝ :=
  variance (condMeasure μ A σ) f

/-- The heat-bath Dirichlet form `𝓔(f, f) = ∑_{x ∈ Λ} μ[Var_x(f)]`. -/
noncomputable def dirichletForm (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
  ∑ x ∈ Λ, expect μ (condVar μ {x} f)

/-- The spectral gap of heat-bath Glauber dynamics for `μ`: the infimum of
`𝓔(f, f) / Var_μ(f)` over all `f` with `Var_μ(f) ≠ 0`. -/
noncomputable def spectralGap (μ : Config Λ → ℝ) : ℝ :=
  ⨅ f : {f : Config Λ → ℝ // variance μ f ≠ 0}, dirichletForm μ f.1 / variance μ f.1

/-- `a` is a function of the spins on `U` alone (it is `𝓕_U`-measurable). -/
def DependsOn (U : Finset Site) (a : Config Λ → ℝ) : Prop :=
  ∀ σ τ : Config Λ, (∀ x : Λ, (x : Site) ∈ U → σ x = τ x) → a σ = a τ

/-- The probability under `μ` that the spins on `B` equal `b`. -/
def marginalProb (μ : Config Λ → ℝ) (B : Finset Site) (b : Site → Bool) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ => ∀ x : Λ, (x : Site) ∈ B → σ x = b x), μ σ

/-- The probability under `μ` that the spins equal `b` on `B` and `e` on `D`. -/
def jointProb (μ : Config Λ → ℝ) (B D : Finset Site) (b e : Site → Bool) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ =>
      (∀ x : Λ, (x : Site) ∈ B → σ x = b x) ∧ (∀ x : Λ, (x : Site) ∈ D → σ x = e x)), μ σ

end CriticalGlauber
