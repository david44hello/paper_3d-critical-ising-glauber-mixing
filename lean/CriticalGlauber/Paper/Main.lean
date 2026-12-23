-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Torus
public import CriticalGlauber.Paper.Corollary62
public import CriticalGlauber.Paper.Theorem11
public import CriticalGlauber.Paper.Theorem51

/-!
# The main theorems

Theorem 1.1, the same for any bound of the couplings, Theorem 4.1, Corollary 4.6,
 Theorem 5.1 with its consequence below the crossover, and Corollary 6.2.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

/-- **Theorem 1.1 (polynomial mixing at criticality).** There is `C` such that for every `L ≥ 2` the bounds `MixingBounds`
hold with the constant `L^C`

* for the Ising law on every nonempty `Λ` in a box of side `L`, with all couplings in `[0, β_c]`, every field `h` and
  every boundary condition `η` (a free boundary is the case of coupling `0` across the boundary),
* for the Ising law on the periodic box `𝕋_L`, with all couplings in `[0, β_c]` and every field `h`.

Input: `HuangDecoupling` for `β_c`. -/
theorem thm_1_1 (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J criticalCoupling →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J criticalCoupling →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) :=
  thm_1_1_proof hodds

/-- **Theorem 1.1 for any bound of the couplings.** The proof of Theorem 1.1 uses of `β_c` only the decoupling estimate.  So if
`HuangDecoupling β` holds for a number `β`, there is `C` such that for every `L ≥ 2` the bounds `MixingBounds` hold with the
constant `L^C` for all couplings in `[0, β]`, for the nonempty subsets of boxes of side `L` and for `𝕋_L` as in Theorem 1.1.
Theorem 1.1 is the case `β = β_c`, for which Huang proved the estimate.  For other `β` the estimate is a condition, and for
`β < 0` there are no such couplings. -/
theorem mixing_of_decoupling {β : ℝ} (hodds : HuangDecoupling β) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J β →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J β →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) :=
  mixing_of_decoupling_proof hodds

/-- **Theorem 4.1 (lower bound on the relaxation time).** The critical coupling is positive, and there is `C` such that for
every `R ≥ 1` the spectral gap of the critical dynamics in the cube `Q_R`, with free boundary and without a field, is at
most `C / R²`.

Inputs: `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`. -/
theorem thm_4_1 {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    0 < criticalCoupling ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → spectralGap (freeMeasure criticalCoupling (cube R)) ≤ C / (R : ℝ) ^ 2 :=
  thm_4_1_proof hpair hratio hplus

/-- **Corollary 4.6 (periodic boxes).** There is `C` such that for every `L ≥ 1` the spectral gap of the critical
dynamics on `𝕋_L`, without a field, is at most `C / L²`.  In `𝕋_2` two bonds join each pair of neighbours.  The last
clause is the same bound when one of the two is removed.

Inputs: `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, and `HuangDecoupling` for `β_c`. -/
theorem cor_4_6 {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
    (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, (∀ L : ℕ, 1 ≤ L →
        spectralGap (torusMeasure L (uniform criticalCoupling) fun _ => 0) ≤ C / (L : ℝ) ^ 2) ∧
      spectralGap (torusMeasure 2 (fun x i => if x i = 0 then criticalCoupling else 0) fun _ => 0) ≤ C / 2 ^ 2 :=
  cor_4_6_proof hpair hratio hplus hodds

/-- **Theorem 5.1 (the ordered side).** Let `ν` be the exponent of the correlation length for `β ↑ β_c`, as in
`DisorderedExponents`.  There are `C` and
a tolerance `δ₀ > 0` such that for every `0 < δ ≤ δ₀`, with `N(t) = excessScale δ (β_c + t)`:

* for all small `t > 0` (how small may depend on `δ`) the scale `N(t)` is the least
  element of a nonempty set, so `N(t) ≥ 1`, and for `L ≥ 2` and all
  couplings in `[0, β_c + t]` the bounds `MixingBounds` hold with the constant `C (2 + L)^C exp (C (L / N(t))²)`, for the
  nonempty subsets of boxes of side `L` and for `𝕋_L` as in Theorem 1.1,
* `N(t) = t^(-ν + o(1))` as `t ↓ 0`.

Inputs: `PairAverageBound`, `AverageRatioBound`, `DisorderedExponents`, `OrderedEstimates`. -/
theorem thm_5_1 {p q ν Δ : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → 1 ≤ excessScale δ (criticalCoupling + t) ∧
        ∀ L : ℕ, 2 ≤ L →
          (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
            ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
              MixingBounds (isingMeasure Λ J h η)
                (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
          ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
            MixingBounds (torusMeasure L J h)
              (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
      Tendsto (fun t => Real.log (excessScale δ (criticalCoupling + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 ν) :=
  thm_5_1_proof hpair hratio hdis hord

/-- **After Theorem 5.1: polynomial mixing on the ordered side below the crossover.** There is `C` such that for every
`ε > 0`, all large `L` (how large may depend on `ε`) and all `0 < t ≤ L^(-1/ν - ε)` the
bounds `MixingBounds` hold with the constant `L^C` for all couplings
in `[0, β_c + t]`, for the nonempty subsets of boxes of side `L` and for `𝕋_L` as in Theorem 1.1.

Inputs: `PairAverageBound`, `AverageRatioBound`, `DisorderedExponents`, `OrderedEstimates`. -/
theorem thm_5_1_window {p q ν Δ : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 < t → t ≤ (L : ℝ) ^ (-(1 / ν) - ε) →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) :=
  thm_5_1_window_proof hpair hratio hdis hord

/-- **Corollary 6.2 (the critical dynamics on `ℤ³`).** Without a field there is exactly one critical Gibbs measure
`μ`, and with `P_t = latticeDynamics β_c t`:

1. for every continuous `F` the dynamics in the cubes converge to `P_t F`, uniformly in the initial configuration and in
   bounded times, and `P_t F` is continuous.  For every `t ≥ 0` and every initial configuration `ξ` there is a law `ν` on the
   configurations, the law of the dynamics at time `t`, with `P_t F(ξ) = ∫ F dν` for all these `F`,
2. `P_0 F = F` and `P_(s+t) F = P_s (P_t F)` for these `F` and `s, t ≥ 0`,
3. if `F` depends only on the spins in a finite set `S`, then `P_t F` has the derivative `P_t (∑_(x ∈ S) (E_x F - F))` in `t ≥ 0`
   (at `t = 0` from the right),
   where `E_x F` is the mean of `F` when the spin at `x` is drawn from its conditional law,
4. `P_t` is reversible for `μ`: `μ[F P_t G] = μ[P_t F G]` for continuous `F`, `G` and `t ≥ 0`,
5. there is an `η > 0` with `FactorizationExponent η`, and for each such `η` there is `C` with the following bounds, where
   `b = p / (2 η)` and `p` is the lower exponent in `AverageRatioBound p q`, `1 < p < q < 3 / 2`.
   For every finite nonempty `S`, every `t ≥ 2`, every function `F` of the spins in `S` with values in `[0, 1]`
   and every initial configuration `ξ`, `|P_t F(ξ) - μ[F]| ≤ C |S| (log t / t)^b`.  So the law of the spins in `S` at time `t` has
   at most this total variation distance from `μ`.  And for every function `f` of the spins in `S` with `|f| ≤ M`,
   `0 ≤ Cov_μ(f, P_t f) ≤ C M² |S|² (log t / t)^(2b)`.

Inputs: `AverageRatioBound`, `PlusBoundaryBound`, and `HuangDecoupling` for `β_c`. -/
theorem cor_6_2 {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
    (hodds : HuangDecoupling criticalCoupling) :
    ∃ μ : ProbabilityMeasure (Site → Bool), (∀ μ', IsGibbsMeasure criticalCoupling μ' ↔ μ' = μ) ∧
      (∀ F : (Site → Bool) → ℝ, Continuous F →
        (∀ T ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ ξ : Site → Bool,
          |cubeDynamics criticalCoupling n t F ξ - latticeDynamics criticalCoupling t F ξ| ≤ ε) ∧
        (∀ t : ℝ, 0 ≤ t → Continuous (latticeDynamics criticalCoupling t F)) ∧
        latticeDynamics criticalCoupling 0 F = F ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → latticeDynamics criticalCoupling (s + t) F =
          latticeDynamics criticalCoupling s (latticeDynamics criticalCoupling t F))) ∧
      (∀ (t : ℝ) (ξ : Site → Bool), 0 ≤ t → ∃ ν : ProbabilityMeasure (Site → Bool), ∀ F : (Site → Bool) → ℝ, Continuous F →
        latticeDynamics criticalCoupling t F ξ = ∫ σ, F σ ∂(ν : Measure (Site → Bool))) ∧
      (∀ (S : Finset Site) (F : (Site → Bool) → ℝ), _root_.DependsOn F (S : Set Site) → ∀ (ξ : Site → Bool) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun s => latticeDynamics criticalCoupling s F ξ)
          (latticeDynamics criticalCoupling t (fun σ => ∑ x ∈ S, (kernelMean criticalCoupling {x} F σ - F σ)) ξ)
          (Set.Ici 0) t) ∧
      (∀ F G : (Site → Bool) → ℝ, Continuous F → Continuous G → ∀ t : ℝ, 0 ≤ t →
        ∫ σ, F σ * latticeDynamics criticalCoupling t G σ ∂(μ : Measure (Site → Bool)) =
          ∫ σ, latticeDynamics criticalCoupling t F σ * G σ ∂(μ : Measure (Site → Bool))) ∧
      (∃ η : ℝ, 0 < η ∧ FactorizationExponent η) ∧
      ∀ η : ℝ, 0 < η → FactorizationExponent η → ∃ C : ℝ,
        (∀ (S : Finset Site) (t : ℝ), S.Nonempty → 2 ≤ t → ∀ F : (Site → Bool) → ℝ, _root_.DependsOn F (S : Set Site) →
          (∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) → ∀ ξ : Site → Bool,
            |latticeDynamics criticalCoupling t F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤
              C * S.card * (Real.log t / t) ^ (p / (2 * η))) ∧
        ∀ (S : Finset Site) (t : ℝ), S.Nonempty → 2 ≤ t → ∀ (f : (Site → Bool) → ℝ) (M : ℝ), _root_.DependsOn f (S : Set Site) →
          (∀ σ, |f σ| ≤ M) →
            0 ≤ ProbabilityTheory.covariance f (latticeDynamics criticalCoupling t f) (μ : Measure (Site → Bool)) ∧
            ProbabilityTheory.covariance f (latticeDynamics criticalCoupling t f) (μ : Measure (Site → Bool)) ≤
              C * M ^ 2 * (S.card : ℝ) ^ 2 * (Real.log t / t) ^ (2 * (p / (2 * η))) :=
  cor_6_2_proof hratio hplus hodds

end CriticalGlauber
