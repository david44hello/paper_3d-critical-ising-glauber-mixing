-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import CriticalGlauber.Proofs.Closure
public import CriticalGlauber.BridgeEnergy
public import CriticalGlauber.BridgeGHS
public import CriticalGlauber.Ising.Field.Critical
public import CriticalGlauber.Ising.Field.Existence
public import CriticalGlauber.Ising.Field.Uniqueness

/-!
# The Ising laws of this package and the lattice library

`isingMeasure` has a coupling for each bond.  For the same coupling on all bonds it is the law of the library `CriticalGlauber.Ising`,
where the boundary condition enters as a field.  So its results on correlations, plus means and Gibbs measures apply.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

/-- If the energies agree, the Ising law is the Gibbs law of the library. -/
theorem expect_eq_gibbsMean {Λ : Finset Site} {J : Couplings} {h : Site → ℝ} {η : Site → Bool} {K : Λ → Λ → ℝ} {k : Λ → ℝ}
    (henergy : ∀ σ : Config Λ, isingEnergy Λ J h η σ = CriticalGlauber.Ising.interaction K k σ) (F : Config Λ → ℝ) :
    expect (isingMeasure Λ J h η) F = CriticalGlauber.Ising.gibbsMean K k F := by
  have hw : ∀ σ : Config Λ, isingWeight Λ J h η σ = CriticalGlauber.Ising.weight K k σ := fun σ => by
    rw [isingWeight, henergy, CriticalGlauber.Ising.weight]
  simp only [expect, isingMeasure, hw, CriticalGlauber.Ising.gibbsMean, CriticalGlauber.Ising.partitionFn, div_mul_eq_mul_div,
    Finset.sum_div]

/-- The same coupling on all bonds, a field and a boundary condition. -/
theorem expect_uniform (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (η : Site → Bool) (F : (Site → Bool) → ℝ) :
    expect (isingMeasure Λ (uniform β) g η) (fun σ => F (extend σ η)) = CriticalGlauber.Ising.kernelMean β Λ g F η :=
  expect_eq_gibbsMean (isingEnergy_uniform β Λ g η) _

/-- The free boundary. -/
theorem expect_free (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) :
    expect (freeMeasure β Λ) (fun σ => F (extend σ fun _ => true)) = CriticalGlauber.Ising.boxExpect β Λ (fun _ => 0) F :=
  expect_eq_gibbsMean (isingEnergy_inside β Λ (fun _ => 0) fun _ => true) _

theorem cube_eq (r : ℕ) : cube r = CriticalGlauber.Ising.cube r := rfl

theorem openCube_eq (r : ℕ) : openCube r = CriticalGlauber.Ising.openCube 0 r := by
  ext y
  simp [openCube, CriticalGlauber.Ising.mem_openCube]

theorem plusMean_eq (β : ℝ) (r : ℕ) : plusMean β r = CriticalGlauber.Ising.plusMean β r := by
  have h := expect_uniform β (openCube r) (fun _ => 0) (fun _ => true) fun σ => spin (σ 0)
  rw [plusMean, h, openCube_eq, CriticalGlauber.Ising.plusMean, CriticalGlauber.Ising.boxMean, CriticalGlauber.Ising.boxExpect,
    CriticalGlauber.Ising.kernelMean]
  simp only [zero_add]
  rfl

theorem magnetization_pos_iff {β : ℝ} (hβ : 0 ≤ β) :
    0 < magnetization β ↔ ∃ c > 0, ∀ r, c ≤ CriticalGlauber.Ising.plusMean β r := by
  simp only [magnetization, plusMean_eq]
  constructor
  · intro h
    exact ⟨_, h, fun r => ciInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact CriticalGlauber.Ising.plusMean_nonneg hβ r⟩ r⟩
  · rintro ⟨c, hc, h⟩
    exact hc.trans_le (le_ciInf h)

theorem criticalCoupling_eq : criticalCoupling = CriticalGlauber.Ising.criticalCoupling := by
  rw [criticalCoupling, CriticalGlauber.Ising.criticalCoupling]
  congr 1
  ext β
  exact and_congr_right fun hβ => magnetization_pos_iff hβ

theorem criticalCoupling_nonneg : 0 ≤ criticalCoupling := Real.sInf_nonneg fun _ h => h.1

/-- The pair correlation of a free box. -/
theorem expect_free_pair (β : ℝ) (Λ : Finset Site) (x y : Site) :
    (expect (freeMeasure β Λ) fun σ => spin (extend σ (fun _ => true) x) * spin (extend σ (fun _ => true) y))
      = CriticalGlauber.Ising.boxCorr β Λ ![x, y] := by
  rw [expect_free β Λ fun σ => spin (σ x) * spin (σ y), CriticalGlauber.Ising.boxCorr]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem pairCorr_eq_aux (β : ℝ) (z : Site) : pairCorr β z = CriticalGlauber.Ising.stateCorr β 2 ![0, z] := by
  rw [pairCorr, CriticalGlauber.Ising.stateCorr]
  congr 1
  funext n
  exact expect_free_pair β (cube n) 0 z

/-- For `β ≥ 0` the limit in the definition of `pairCorr` exists. -/
theorem tendsto_pairCorr {β : ℝ} (hβ : 0 ≤ β) (z : Site) :
    Tendsto (fun n : ℕ => expect (freeMeasure β (cube n)) fun σ =>
      spin (extend σ (fun _ => true) 0) * spin (extend σ (fun _ => true) z)) atTop (𝓝 (pairCorr β z)) := by
  simp only [expect_free_pair]
  rw [pairCorr_eq_aux]
  exact CriticalGlauber.Ising.tendsto_boxCorr hβ _

theorem pairCorr_eq {β : ℝ} (hβ : 0 ≤ β) (z : Site) : pairCorr β z = CriticalGlauber.Ising.stateCorr β 2 ![0, z] := by
  have h := tendsto_pairCorr hβ z
  simp only [expect_free_pair] at h
  exact tendsto_nhds_unique h (CriticalGlauber.Ising.tendsto_boxCorr hβ _)

theorem cubeAverage_eq (r : ℕ) : cubeAverage r = CriticalGlauber.Ising.cubeAverage CriticalGlauber.Ising.criticalCorr r := by
  rw [cubeAverage, CriticalGlauber.Ising.cubeAverage, CriticalGlauber.Ising.criticalCorr, ← criticalCoupling_eq]
  simp only [pairCorr_eq criticalCoupling_nonneg]
  rfl

theorem PairAverageBound.lattice (h : PairAverageBound) : CriticalGlauber.Ising.PairAverageBound CriticalGlauber.Ising.criticalCorr := by
  obtain ⟨c, C, hc, h⟩ := h
  refine ⟨c, C, hc, fun x r hr hx => ?_⟩
  have h1 := h x r hr hx
  rwa [cubeAverage_eq, pairCorr_eq criticalCoupling_nonneg, criticalCoupling_eq] at h1

theorem AverageRatioBound.lattice {p q : ℝ} (h : AverageRatioBound p q) :
    CriticalGlauber.Ising.AverageRatioBound CriticalGlauber.Ising.criticalCorr := by
  obtain ⟨c, C, hc, hr⟩ := h.ratio
  refine ⟨p - 1, 3 / 2 - q, c, C, sub_pos.mpr h.one_lt, sub_pos.mpr h.lt_three_halves, hc, fun r L h1 h2 => ?_⟩
  rw [add_sub_cancel, sub_sub_cancel, ← cubeAverage_eq, ← cubeAverage_eq]
  exact hr r L h1 h2

theorem PlusBoundaryBound.lattice (h : PlusBoundaryBound) :
    CriticalGlauber.Ising.PlusBoundaryBound CriticalGlauber.Ising.criticalCorr
      (CriticalGlauber.Ising.plusMean CriticalGlauber.Ising.criticalCoupling) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun r hr => ?_⟩
  rw [← criticalCoupling_eq, ← plusMean_eq, ← cubeAverage_eq]
  exact h r hr

theorem criticalCoupling_pos {p q : ℝ} (h : AverageRatioBound p q) : 0 < criticalCoupling := by
  rw [criticalCoupling_eq]
  exact CriticalGlauber.Ising.criticalCoupling_pos h.lattice

theorem kernelMean_eq (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) (ξ : Site → Bool) :
    kernelMean β Λ F ξ = CriticalGlauber.Ising.kernelMean β Λ (fun _ => 0) F ξ := expect_uniform β Λ (fun _ => 0) ξ F

theorem isGibbsMeasure_iff (β : ℝ) (μ : ProbabilityMeasure (Site → Bool)) :
    IsGibbsMeasure β μ ↔ CriticalGlauber.Ising.IsGibbsMeasure β (fun _ => 0) μ := by
  simp only [IsGibbsMeasure, CriticalGlauber.Ising.IsGibbsMeasure, kernelMean_eq]

theorem cubeAverage_pos {r : ℕ} (hr : 1 ≤ r) : 0 < cubeAverage r := by
  rw [cubeAverage_eq, CriticalGlauber.Ising.criticalCorr, ← criticalCoupling_eq]
  exact CriticalGlauber.Ising.avg_pos criticalCoupling_nonneg hr

/-- The averages of the critical pair correlation tend to zero. -/
theorem tendsto_cubeAverage {p q : ℝ} (hratio : AverageRatioBound p q) : Tendsto cubeAverage atTop (𝓝 0) := by
  obtain ⟨c, C, hc, h⟩ := hratio.ratio
  have hlim : Tendsto (fun L : ℕ => cubeAverage 1 / c * ((L : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul (cubeAverage 1 / c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with L hL using (cubeAverage_pos hL).le
  · filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h1 := (h 1 L le_rfl hL).1
    rw [Nat.cast_one, div_one, le_div_iff₀ (cubeAverage_pos hL)] at h1
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL1 hratio.one_lt.le
    have h3 : c * L * cubeAverage L ≤ cubeAverage 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc.le) (cubeAverage_pos hL).le).trans h1
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    linarith

/-- At the critical coupling the mean of a central spin with plus boundary tends to zero. -/
theorem tendsto_plusMean {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    Tendsto (plusMean criticalCoupling) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hplus
  have hlim : Tendsto (fun r => C * √(cubeAverage r)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_cubeAverage hratio)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (Eventually.of_forall fun r => ?_) ?_
  · rw [plusMean_eq]
    exact CriticalGlauber.Ising.plusMean_nonneg criticalCoupling_nonneg r
  · filter_upwards [eventually_ge_atTop 1] with r hr using hC r hr

/-- Given `AverageRatioBound` and `PlusBoundaryBound`, there is exactly one critical Gibbs measure without a field. -/
theorem exists_unique_gibbs {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    ∃ μ : ProbabilityMeasure (Site → Bool), ∀ μ', IsGibbsMeasure criticalCoupling μ' ↔ μ' = μ := by
  obtain ⟨μ, hμ⟩ := CriticalGlauber.Ising.exists_gibbs criticalCoupling fun _ => 0
  refine ⟨μ, fun μ' => ?_⟩
  rw [isGibbsMeasure_iff]
  refine ⟨fun h => ?_, fun h => h ▸ hμ⟩
  refine CriticalGlauber.Ising.gibbs_unique criticalCoupling_nonneg (fun _ => 0) (fun x => ?_) h hμ
  have hlim : Tendsto (fun r => 2 * CriticalGlauber.Ising.plusMean criticalCoupling r) atTop (𝓝 0) := by
    simpa [plusMean_eq] using (tendsto_plusMean hratio hplus).const_mul 2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with r hr using (CriticalGlauber.Ising.influence_zero_field _ hr).symm

/-- Huang's Lemma 4.8 (the input (G2) of Theorem 4.1), from the inequality of Griffiths, Hurst and Sherman, the bound
`PlusBoundaryBound` for the plus mean, and `AverageRatioBound`. -/
theorem pairCorr_sub_free_le (hratio : ∃ p q, AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → ∀ x ∈ cube (R / 2), ∀ y ∈ cube (R / 2),
      (expect (freeMeasure criticalCoupling (cube R)) fun σ =>
        spin (extend σ (fun _ => true) x) * spin (extend σ (fun _ => true) y)) ≤ pairCorr criticalCoupling (y - x) ∧
      pairCorr criticalCoupling (y - x) - C * cubeAverage R ≤ expect (freeMeasure criticalCoupling (cube R)) fun σ =>
        spin (extend σ (fun _ => true) x) * spin (extend σ (fun _ => true) y) := by
  obtain ⟨p, q, hratio⟩ := hratio
  obtain ⟨c, C₁, hc, hr⟩ := hratio.ratio
  obtain ⟨C₂, hC₂⟩ := hplus
  have hβ := criticalCoupling_nonneg
  refine ⟨C₂ ^ 2 * (|C₁| * 2 ^ q), fun R hR x hx y hy => ?_⟩
  have hxR : x ∈ CriticalGlauber.Ising.cube R := CriticalGlauber.Ising.cube_mono (Nat.div_le_self R 2) hx
  have hyR : y ∈ CriticalGlauber.Ising.cube R := CriticalGlauber.Ising.cube_mono (Nat.div_le_self R 2) hy
  rw [expect_free_pair, pairCorr_eq hβ, ← CriticalGlauber.Ising.pair_eq_sub hβ]
  refine ⟨CriticalGlauber.Ising.boxCorr_le_stateCorr hβ ![x, y] fun i => by fin_cases i <;> assumption, ?_⟩
  have h1 := CriticalGlauber.Ising.stateCorr_le_boxCorr_add hβ hR hx hy
  have hr1 : 1 ≤ R - R / 2 := by omega
  have hrR : R - R / 2 ≤ R := Nat.sub_le _ _
  have hr0 : (0 : ℝ) < (R - R / 2 : ℕ) := by exact_mod_cast hr1
  have h2 := hC₂ _ hr1
  rw [plusMean_eq] at h2
  have h3 : CriticalGlauber.Ising.plusMean criticalCoupling (R - R / 2) ^ 2 ≤ C₂ ^ 2 * cubeAverage (R - R / 2) := by
    have h := pow_le_pow_left₀ (CriticalGlauber.Ising.plusMean_nonneg hβ _) h2 2
    rwa [mul_pow, Real.sq_sqrt (cubeAverage_pos hr1).le] at h
  have h4 := (hr _ R hr1 hrR).2
  rw [div_le_iff₀ (cubeAverage_pos hR)] at h4
  have hbase : (R : ℝ) / (R - R / 2 : ℕ) ≤ 2 := by
    rw [div_le_iff₀ hr0]
    have : R ≤ 2 * (R - R / 2) := by omega
    exact_mod_cast this
  have hq : 0 ≤ q := by linarith [hratio.one_lt, hratio.lt]
  have h5 : ((R : ℝ) / (R - R / 2 : ℕ)) ^ q ≤ 2 ^ q := Real.rpow_le_rpow (by positivity) hbase hq
  have h6 : C₁ * ((R : ℝ) / (R - R / 2 : ℕ)) ^ q ≤ |C₁| * 2 ^ q :=
    mul_le_mul (le_abs_self _) h5 (by positivity) (abs_nonneg _)
  have h7 : cubeAverage (R - R / 2) ≤ |C₁| * 2 ^ q * cubeAverage R :=
    h4.trans (mul_le_mul_of_nonneg_right h6 (cubeAverage_pos hR).le)
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg C₂)
  change _ ≤ CriticalGlauber.Ising.boxCorr criticalCoupling (CriticalGlauber.Ising.cube R) ![x, y]
  linarith

end CriticalGlauber
