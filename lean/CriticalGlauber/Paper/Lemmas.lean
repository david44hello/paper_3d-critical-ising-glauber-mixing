-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import CriticalGlauber.Proofs.Doeblin
public import CriticalGlauber.Proofs.TwoBlock
public import CriticalGlauber.Proofs.BlockComparison
public import CriticalGlauber.Proofs.Entropy
public import CriticalGlauber.Proofs.Poisson
public import CriticalGlauber.Proofs.SmallVolume

/-!
# Lemmas 3.1 to 3.4 of the paper, and two facts about the definitions

* Lemma 3.1 (Doeblin bound on maximal correlation), both claims: `lem_3_1_condExp`, `lem_3_1_maxCorr`.
* Lemma 3.2 (two-block spectral bound): `lem_3_2`.
* Lemma 3.3 (block comparison): `lem_3_3`.
* Lemma 3.4 (small volumes, uniformly in the field), for every finite `Λ`: `lem_3_4`.
* `heatBathSemigroup_summable`: the series that defines the semigroup converges.
* `dirichletPair_self`: the bilinear Dirichlet form on the diagonal is `dirichletForm`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

section Doeblin

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Lemma 3.1, first claim.** Let `p` be the joint law of `(X, Y)` on finite sets, with
`p ≥ e^{-K} p_X ⊗ p_Y` for some `K ≥ 0`. For every `g` with `E g(Y) = 0`,
`‖E[g(Y) | X]‖₂² ≤ (1 - e^{-K})² ‖g‖₂²`. Here `p_X x = ∑_y p x y`, `p_Y y = ∑_x p x y`, and
`‖E[g(Y) | X]‖₂² = ∑_x (∑_y p x y g y)² / p_X x`. -/
theorem lem_3_1_condExp (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (K : ℝ) (hK : 0 ≤ K)
    (hdens : ∀ x y, Real.exp (-K) * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (g : β → ℝ) (hg : ∑ y, (∑ x, p x y) * g y = 0) :
    ∑ x, (∑ y, p x y * g y) ^ 2 / ∑ y, p x y ≤
      (1 - Real.exp (-K)) ^ 2 * ∑ y, (∑ x, p x y) * g y ^ 2 :=
  lem_3_1_condExp_proof p hp hp1 K hK hdens g hg

/-- **Lemma 3.1, second claim.** Under the same hypotheses the maximal correlation of `σ(X)`
and `σ(Y)` is at most `1 - e^{-K}`: for centred `φ(X)` and `ψ(Y)`,
`E[φ(X) ψ(Y)] ≤ (1 - e^{-K}) ‖φ‖₂ ‖ψ‖₂`. -/
theorem lem_3_1_maxCorr (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (K : ℝ) (hK : 0 ≤ K)
    (hdens : ∀ x y, Real.exp (-K) * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (φ : α → ℝ) (ψ : β → ℝ) (hφ : ∑ x, (∑ y, p x y) * φ x = 0)
    (hψ : ∑ y, (∑ x, p x y) * ψ y = 0) :
    ∑ x, ∑ y, p x y * φ x * ψ y ≤
      (1 - Real.exp (-K)) * Real.sqrt (∑ x, (∑ y, p x y) * φ x ^ 2) *
        Real.sqrt (∑ y, (∑ x, p x y) * ψ y ^ 2) :=
  lem_3_1_maxCorr_proof p hp hp1 K hK hdens φ ψ hφ hψ

end Doeblin

/-- **Lemma 3.2 (two-block spectral bound).** Let `μ` be a probability measure with full
support on the configurations of `Λ ⊆ B₁ ∪ B₂`, and put `U = Λ ∖ B₂`, `V = Λ ∖ B₁`. If `κ ≥ 0`
bounds the correlation of every centred `𝓕_U`-measurable `a` with every centred
`𝓕_V`-measurable `b` (so the maximal correlation of `𝓕_U` and `𝓕_V` is at most `κ`), then
`μ[Var_{B₁}(f)] + μ[Var_{B₂}(f)] ≥ (1 - κ) Var_μ(f)` for every `f`. -/
theorem lem_3_2 {Λ : Finset Site} (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (B₁ B₂ : Finset Site) (hcover : Λ ⊆ B₁ ∪ B₂) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ a b : Config Λ → ℝ, DependsOn (Λ \ B₂) a → DependsOn (Λ \ B₁) b →
      expect μ a = 0 → expect μ b = 0 →
      expect μ (fun σ => a σ * b σ) ≤
        κ * Real.sqrt (expect μ fun σ => a σ ^ 2) * Real.sqrt (expect μ fun σ => b σ ^ 2))
    (f : Config Λ → ℝ) :
    (1 - κ) * variance μ f ≤ expect μ (condVar μ B₁ f) + expect μ (condVar μ B₂ f) :=
  lem_3_2_proof μ hμ hμ1 B₁ B₂ hcover κ hκ0 hκ f

/-- **Lemma 3.3 (block comparison).** In the setting of Lemma 3.2, for the Ising measure
`μ = μ^η_{Λ,J,h}` with `Λ` nonempty: if `g ≥ 0` is at most the spectral gap of every
conditional measure `μ(· | σ_{Λ ∖ B_i} = τ)` (the Ising measure on `Λ ∩ B_i` with boundary
condition `τ` and `η`), for `i = 1, 2`, then `gap(μ) ≥ (1 - κ) g / 2`.  If `Λ ∩ B_i` is empty,
Lean's gap is `0`, so `g = 0`. -/
theorem lem_3_3 (Λ : Finset Site) (hne : Λ.Nonempty) (J : Couplings) (h : Site → ℝ)
    (η : Site → Bool) (B₁ B₂ : Finset Site) (hcover : Λ ⊆ B₁ ∪ B₂) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ a b : Config Λ → ℝ, DependsOn (Λ \ B₂) a → DependsOn (Λ \ B₁) b →
      expect (isingMeasure Λ J h η) a = 0 → expect (isingMeasure Λ J h η) b = 0 →
      expect (isingMeasure Λ J h η) (fun σ => a σ * b σ) ≤
        κ * Real.sqrt (expect (isingMeasure Λ J h η) fun σ => a σ ^ 2) *
          Real.sqrt (expect (isingMeasure Λ J h η) fun σ => b σ ^ 2))
    (g : ℝ) (hg0 : 0 ≤ g)
    (hg : ∀ σ : Config Λ, g ≤ spectralGap (isingMeasure (Λ ∩ B₁) J h (extend σ η)) ∧
      g ≤ spectralGap (isingMeasure (Λ ∩ B₂) J h (extend σ η))) :
    (1 - κ) / 2 * g ≤ spectralGap (isingMeasure Λ J h η) :=
  lem_3_3_proof Λ hne J h η B₁ B₂ hcover κ hκ0 hκ g hg0 hg

/-- **Lemma 3.4 (small volumes, uniformly in the field).** For every `β`, every nonempty finite
`Λ` with `n` sites, all couplings in `[0, β]`, every field and every boundary condition,
`gap(μ) ≥ e^{-12 β (n + 1)}`. (Printed for boxes; this holds for every finite `Λ`.) -/
theorem lem_3_4 (β : ℝ) (Λ : Finset Site) (hne : Λ.Nonempty) (J : Couplings)
    (hJ : CouplingsBetween J β) (h : Site → ℝ) (η : Site → Bool) :
    Real.exp (-12 * β * ((Λ.card : ℝ) + 1)) ≤ spectralGap (isingMeasure Λ J h η) :=
  lem_3_4_proof β Λ hne J hJ h η

/-- The Poisson series defining `heatBathSemigroup` converges (absolutely), for every weight
function, time, function and configuration. -/
theorem heatBathSemigroup_summable {Λ : Finset Site} (μ : Config Λ → ℝ) (t : ℝ)
    (f : Config Λ → ℝ) (σ : Config Λ) :
    Summable fun k : ℕ => Real.exp (-((Λ.card : ℝ) * t)) * ((Λ.card : ℝ) * t) ^ k /
      (k.factorial : ℝ) * (heatBathStep μ)^[k] f σ :=
  heatBathSemigroup_summable_proof μ t f σ

/-- The bilinear Dirichlet form on the diagonal is the Dirichlet form: `𝓔(f, f)`. -/
theorem dirichletPair_self {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) :
    dirichletPair μ f f = dirichletForm μ f :=
  dirichletPair_self_proof μ f

end CriticalGlauber
