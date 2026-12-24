-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.Rate
public import CriticalGlauber.Paper.Theorem11

/-! # Corollary 6.2: the critical dynamics on `ℤ³` -/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

/-- The choice of `η` before Corollary 6.2. -/
theorem exists_factorizationExponent (hodds : HuangDecoupling criticalCoupling) : ∃ η : ℝ, 0 < η ∧ FactorizationExponent η := by
  obtain ⟨C, hC⟩ := thm_1_1_proof hodds
  have hη : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max C 1, hη, (3 : ℝ) ^ max C 1, fun r ξ hr f hf => ?_⟩
  have hbox : InBox (cube r) (fun _ => -(r : ℤ)) (2 * r + 1) := fun x hx i => by
    have := mem_cube.mp hx i
    push_cast
    constructor <;> omega
  have h := (hC (2 * r + 1) (by omega)).1 (fun _ => -(r : ℤ)) (cube r) hbox (cube_nonempty r) (uniform criticalCoupling) (fun _ => 0) ξ
    fun _ _ => ⟨criticalCoupling_nonneg, le_rfl⟩
  refine (h.factorization f hf).trans (mul_le_mul_of_nonneg_right ?_ (singleEnt_nonneg (h4_isingMeasure_pos _ _ _) hf))
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  rw [← Real.mul_rpow (by norm_num) (by positivity)]
  have h1 : (1 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  exact (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left C 1)).trans
    (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hη.le)

section Rate

variable {p q η : ℝ} {μ : ProbabilityMeasure (Site → Bool)}

theorem exists_convergence_rate (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) (hη : 0 < η)
    (hfact : FactorizationExponent η) (hμ : IsGibbsMeasure criticalCoupling μ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Finset Site) (t : ℝ), 2 ≤ t → ∀ F : Observable, _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site) →
        (∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) → ∀ ξ : Site → Bool,
          |limitEvolution criticalCoupling t F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤
            C * S.card * (Real.log t / t) ^ (p / (2 * η)) := by
  obtain ⟨C, hC, h⟩ := exists_site_rate hratio hplus hη hfact
  refine ⟨2 * C, by positivity, fun S t ht F hF h01 ξ => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  refine abs_sub_integral_le hμ ht0 F (fun ξ ξ' => ?_) ξ
  refine (abs_limitEvolution_sub_le criticalCoupling_nonneg ht0 hF h01 ξ ξ').trans ?_
  have h1 := Finset.sum_le_card_nsmul S _ _ fun x _ => h t ht x
  rw [nsmul_eq_mul] at h1
  linarith

/-- The same bound for the half of the time. -/
theorem exists_half_rate (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) (hη : 0 < η)
    (hfact : FactorizationExponent η) (hμ : IsGibbsMeasure criticalCoupling μ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : Finset Site) (t : ℝ), S.Nonempty → 2 ≤ t → ∀ F : Observable, _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site) →
        (∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) → ∀ ξ : Site → Bool,
          |limitEvolution criticalCoupling (t / 2) F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤
            C * S.card * (Real.log t / t) ^ (p / (2 * η)) := by
  obtain ⟨C, hC, h⟩ := exists_convergence_rate hratio hplus hη hfact hμ
  have hp : 0 < p := by linarith [hratio.one_lt]
  set b := p / (2 * η) with hb
  have hb0 : 0 < b := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := (Real.log 2 / 4) ^ b with hc
  have hc0 : 0 < c := by positivity
  refine ⟨C * 2 ^ b + c⁻¹, by positivity, fun S t hS ht F hF h01 ξ => ?_⟩
  have ht0 : 0 < t := by linarith
  have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hS.card_pos
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  set X := (Real.log t / t) ^ b with hX
  have hX0 : 0 ≤ X := by positivity
  by_cases h4 : 4 ≤ t
  · refine (h S (t / 2) (by linarith) F hF h01 ξ).trans ?_
    have h1 : (Real.log (t / 2) / (t / 2)) ^ b ≤ 2 ^ b * X := by
      rw [hX, ← Real.mul_rpow (by norm_num) (by positivity)]
      have h2 : 0 ≤ Real.log (t / 2) := Real.log_nonneg (by linarith)
      refine Real.rpow_le_rpow (by positivity) ?_ hb0.le
      have h3 : Real.log (t / 2) ≤ Real.log t := Real.log_le_log (by positivity) (by linarith)
      rw [div_div_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) ht0.le
    have h2 : 0 ≤ C * S.card := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have h5 : 0 ≤ c⁻¹ * S.card * X := by positivity
    calc C * S.card * (Real.log (t / 2) / (t / 2)) ^ b ≤ C * S.card * (2 ^ b * X) := h3
      _ ≤ C * S.card * (2 ^ b * X) + c⁻¹ * S.card * X := le_add_of_nonneg_right h5
      _ = _ := by ring
  · push Not at h4
    have h1 : c ≤ X := by
      refine Real.rpow_le_rpow (by positivity) ?_ hb0.le
      exact div_le_div₀ hlog.le (Real.log_le_log (by norm_num) ht) ht0 h4.le
    have h2 := limitEvolution_mem criticalCoupling (by linarith : 0 ≤ t / 2) h01 ξ
    have h3 : 0 ≤ ∫ σ, F σ ∂(μ : Measure (Site → Bool)) := integral_nonneg fun σ => (h01 σ).1
    have h5 : ∫ σ, F σ ∂(μ : Measure (Site → Bool)) ≤ 1 := by
      have := integral_mono (μ := (μ : Measure (Site → Bool))) (integrable_coe F) (integrable_const (1 : ℝ)) fun σ => (h01 σ).2
      simpa using this
    have h6 : |limitEvolution criticalCoupling (t / 2) F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine h6.trans ?_
    have h7 : 1 ≤ c⁻¹ * X := by
      rw [inv_mul_eq_div, one_le_div hc0]
      exact h1
    have h8 : c⁻¹ * X ≤ c⁻¹ * S.card * X := by
      have := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ c⁻¹ * X)
      linarith
    have h9 : 0 ≤ C * 2 ^ b * S.card * X := by positivity
    calc (1 : ℝ) ≤ c⁻¹ * S.card * X := h7.trans h8
      _ ≤ C * 2 ^ b * S.card * X + c⁻¹ * S.card * X := le_add_of_nonneg_left h9
      _ = _ := by ring

/-- The bound for functions with values in `[-M, M]`. -/
theorem abs_sub_le_of_abs_le (hμ : IsGibbsMeasure criticalCoupling μ) {s : ℝ} (hs : 0 ≤ s) {S : Finset Site} {ε M : ℝ}
    (h : ∀ F : Observable, _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site) → (∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) → ∀ ξ : Site → Bool,
      |limitEvolution criticalCoupling s F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤ ε)
    (f : Observable) (hf : _root_.DependsOn (f : (Site → Bool) → ℝ) (S : Set Site)) (hM : ∀ σ, |f σ| ≤ M) (ξ : Site → Bool) :
    |limitEvolution criticalCoupling s f ξ - ∫ σ, f σ ∂(μ : Measure (Site → Bool))| ≤ 2 * M * ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ξ)
  rcases hM0.eq_or_lt with rfl | hM0
  · have h0 : f = (0 : ℝ) • f := by
      ext σ
      simpa using abs_nonpos_iff.mp (hM σ)
    have h1 : limitEvolution criticalCoupling s f = 0 := by rw [h0, limitEvolution_smul _ hs, zero_smul]
    have h2 : ∫ σ, f σ ∂(μ : Measure (Site → Bool)) = 0 := by
      rw [integral_congr_ae (Eventually.of_forall fun σ => abs_nonpos_iff.mp (hM σ))]
      simp
    rw [h1, h2]
    simp
  · set F : Observable := (2 * M)⁻¹ • (f + M • (1 : Observable)) with hF
    have hval : ∀ σ, F σ = (2 * M)⁻¹ * (f σ + M) := fun σ => by
      simp [hF]
      ring
    have h1 := h F (fun σ τ hστ => by rw [hval, hval, hf hστ]) (fun σ => ?_) ξ
    · have h2 : limitEvolution criticalCoupling s F ξ = (2 * M)⁻¹ * (limitEvolution criticalCoupling s f ξ + M) := by
        rw [hF, limitEvolution_smul _ hs, limitEvolution_add_apply _ hs, limitEvolution_smul _ hs, limitEvolution_one _ hs]
        simp
        ring
      have h3 : ∫ σ, F σ ∂(μ : Measure (Site → Bool)) = (2 * M)⁻¹ * (∫ σ, f σ ∂(μ : Measure (Site → Bool)) + M) := by
        simp only [hval]
        rw [integral_const_mul, integral_add (integrable_coe f) (integrable_const _)]
        simp
      rw [h2, h3, ← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)] at h1
      exact h1
    · have h2 := abs_le.mp (hM σ)
      rw [hval, inv_mul_le_iff₀ (by positivity)]
      exact ⟨mul_nonneg (by positivity) (by linarith), by linarith⟩

end Rate

/-- **Corollary 6.2.** -/
theorem cor_6_2_proof {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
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
              C * M ^ 2 * (S.card : ℝ) ^ 2 * (Real.log t / t) ^ (2 * (p / (2 * η))) := by
  obtain ⟨μ, hμ⟩ := exists_unique_gibbs hratio hplus
  have hG : IsGibbsMeasure criticalCoupling μ := (hμ μ).2 rfl
  have hβ := criticalCoupling_nonneg
  have hP : ∀ {t : ℝ}, 0 ≤ t → ∀ {F : (Site → Bool) → ℝ} (hF : Continuous F),
      latticeDynamics criticalCoupling t F = limitEvolution criticalCoupling t ⟨F, hF⟩ := fun ht F hF =>
    latticeDynamics_eq_limitEvolution criticalCoupling ht ⟨F, hF⟩
  refine ⟨μ, hμ, fun F hF => ⟨fun T ε hε => latticeDynamics_converges hβ hF T hε, fun t ht => latticeDynamics_continuous hβ hF ht,
    latticeDynamics_zero _ F, fun s t hs ht => latticeDynamics_add hβ hF hs ht⟩, fun t ξ ht => ?_,
    fun S F hF ξ t ht => latticeDynamics_hasDerivWithinAt hβ hF ξ ht, fun F G hF hG' t ht => ?_, exists_factorizationExponent hodds,
    fun η hη hfact => ?_⟩
  · obtain ⟨ν, hν⟩ := exists_law criticalCoupling ht ξ
    refine ⟨ν, fun F hF => ?_⟩
    rw [hP ht hF]
    exact hν ⟨F, hF⟩
  · rw [hP ht hF, hP ht hG']
    exact limitEvolution_reversible hG ht ⟨F, hF⟩ ⟨G, hG'⟩
  · obtain ⟨C₁, hC₁, h1⟩ := exists_convergence_rate hratio hplus hη hfact hG
    obtain ⟨C₂, hC₂, h2⟩ := exists_half_rate hratio hplus hη hfact hG
    refine ⟨C₁ + 4 * C₂ ^ 2, fun S t hS ht F hF h01 ξ => ?_, fun S t hS ht f M hf hM => ?_⟩
    · have hc := continuous_of_dependsOn hF
      have ht0 : 0 ≤ t := by linarith
      rw [hP ht0 hc]
      refine (h1 S t ht ⟨F, hc⟩ hF h01 ξ).trans ?_
      have h3 : 0 ≤ Real.log t / t := div_nonneg (Real.log_nonneg (by linarith)) ht0
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      linarith [sq_nonneg C₂]
    · have hc := continuous_of_dependsOn hf
      have ht0 : 0 ≤ t := by linarith
      have h3 : 0 ≤ Real.log t / t := div_nonneg (Real.log_nonneg (by linarith)) ht0
      set X := (Real.log t / t) ^ (p / (2 * η)) with hX
      have hX0 : 0 ≤ X := by positivity
      rw [hP ht0 hc]
      have h4 := covariance_eq_square hG (by linarith : 0 ≤ t / 2) ⟨f, hc⟩
      rw [add_halves] at h4
      change ProbabilityTheory.covariance f _ _ = _ at h4
      rw [h4]
      refine ⟨integral_nonneg fun σ => sq_nonneg _, ?_⟩
      have h5 := abs_sub_le_of_abs_le hG (by linarith : 0 ≤ t / 2) (fun F hF h01 ξ => h2 S t hS ht F hF h01 ξ) ⟨f, hc⟩ hf hM
      have h6 : ∀ σ : Site → Bool, (limitEvolution criticalCoupling (t / 2) ⟨f, hc⟩ σ - ∫ τ, f τ ∂(μ : Measure (Site → Bool))) ^ 2 ≤
          (2 * M * (C₂ * S.card * X)) ^ 2 := fun σ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h5 σ) 2
      have h7 : ∫ σ, (limitEvolution criticalCoupling (t / 2) ⟨f, hc⟩ σ - ∫ τ, f τ ∂(μ : Measure (Site → Bool))) ^ 2
          ∂(μ : Measure (Site → Bool)) ≤ (2 * M * (C₂ * S.card * X)) ^ 2 := by
        have h8 : Continuous fun σ => (limitEvolution criticalCoupling (t / 2) ⟨f, hc⟩ σ - ∫ τ, f τ ∂(μ : Measure (Site → Bool))) ^ 2 :=
          ((limitEvolution criticalCoupling (t / 2) ⟨f, hc⟩).continuous.sub continuous_const).pow 2
        have h9 := integral_mono (μ := (μ : Measure (Site → Bool))) (integrable_coe ⟨_, h8⟩)
          (integrable_const ((2 * M * (C₂ * S.card * X)) ^ 2)) h6
        simpa using h9
      refine h7.trans ?_
      have h10 : (Real.log t / t) ^ (2 * (p / (2 * η))) = X ^ 2 := by
        rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul h3]
        congr 1
        push_cast
        ring
      rw [h10]
      have h11 : 0 ≤ C₁ * M ^ 2 * (S.card : ℝ) ^ 2 * X ^ 2 := by positivity
      calc (2 * M * (C₂ * S.card * X)) ^ 2 = 4 * C₂ ^ 2 * M ^ 2 * (S.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ C₁ * M ^ 2 * (S.card : ℝ) ^ 2 * X ^ 2 + 4 * C₂ ^ 2 * M ^ 2 * (S.card : ℝ) ^ 2 * X ^ 2 := le_add_of_nonneg_left h11
        _ = _ := by ring

end CriticalGlauber
