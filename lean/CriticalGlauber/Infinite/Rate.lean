-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Scales
public import CriticalGlauber.Gap.TorusCompare
public import CriticalGlauber.Infinite.Order
public import CriticalGlauber.Infinite.Shift
public import CriticalGlauber.Infinite.Sharp

/-!
# The rate of convergence of the critical dynamics on `ℤ³`

The dynamics from the plus and from the minus configuration are compared with the dynamics in a cube `Q_r` with frozen plus and minus spins
outside.  In the cube the entropy factorization gives mixing in a time of the order `r^η log r`, and the two equilibrium means at the centre
differ by the plus mean at distance `r + 1`.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

/-! ### The equilibrium means at the centre of a cube -/

theorem isingMeasure_flip (Λ : Finset Site) (J : Couplings) (η : Site → Bool) (σ : Config Λ) :
    isingMeasure Λ J (fun _ => 0) (fun x => !η x) (fun x => !σ x) = isingMeasure Λ J (fun _ => 0) η σ := by
  have hext : ∀ (σ : Config Λ) (x : Site), extend (fun x => !σ x) (fun x => !η x) x = !extend σ η x := fun σ x => by
    unfold extend
    split_ifs <;> rfl
  have hE : ∀ σ : Config Λ, isingEnergy Λ J (fun _ => 0) (fun x => !η x) (fun x => !σ x) = isingEnergy Λ J (fun _ => 0) η σ := fun σ => by
    unfold isingEnergy
    simp only [hext, spin_not, zero_mul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
  have hinv : Function.Involutive fun (σ : Config Λ) (x : Λ) => !σ x := fun σ => by funext x; simp
  unfold isingMeasure isingWeight
  rw [hE]
  congr 1
  exact (Fintype.sum_equiv hinv.toPerm _ _ fun τ => by rw [← hE]; rfl).symm

theorem expect_boundary_flip (Λ : Finset Site) (J : Couplings) (η : Site → Bool) (F : Config Λ → ℝ) :
    expect (isingMeasure Λ J (fun _ => 0) fun x => !η x) F = expect (isingMeasure Λ J (fun _ => 0) η) fun σ => F fun x => !σ x := by
  have hinv : Function.Involutive fun (σ : Config Λ) (x : Λ) => !σ x := fun σ => by funext x; simp
  unfold expect
  refine (Fintype.sum_equiv hinv.toPerm _ _ fun σ => ?_).symm
  change isingMeasure Λ J (fun _ => 0) η σ * F (fun x => !σ x) =
    isingMeasure Λ J (fun _ => 0) (fun x => !η x) (fun x => !σ x) * F fun x => !σ x
  rw [isingMeasure_flip]

theorem openCube_succ (r : ℕ) : openCube (r + 1) = cube r := by
  ext x
  simp only [openCube, cube, Fintype.mem_piFinset, Finset.mem_Ioo, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem plusMean_succ (β : ℝ) (r : ℕ) : plusMean β (r + 1) =
    expect (isingMeasure (cube r) (uniform β) (fun _ => 0) fun _ => true) fun σ => spin (extend σ (fun _ => true) 0) := by
  unfold plusMean
  rw [openCube_succ]

theorem zero_mem_cube (r : ℕ) : (0 : Site) ∈ cube r := mem_cube.mpr fun i => by simp

/-- The difference of the two equilibrium probabilities of a plus spin at the centre. -/
theorem equilibrium_difference (β : ℝ) (r : ℕ) :
    (expect (isingMeasure (cube r) (uniform β) (fun _ => 0) fun _ => true) fun σ => plusAt 0 (extend σ fun _ => true)) -
      (expect (isingMeasure (cube r) (uniform β) (fun _ => 0) fun _ => false) fun σ => plusAt 0 (extend σ fun _ => false)) =
      plusMean β (r + 1) := by
  have h0 := zero_mem_cube r
  have h1 : (expect (isingMeasure (cube r) (uniform β) (fun _ => 0) fun _ => false) fun σ => plusAt 0 (extend σ fun _ => false)) =
      expect (isingMeasure (cube r) (uniform β) (fun _ => 0) fun _ => true) fun σ => 1 - plusAt 0 (extend σ fun _ => true) := by
    refine (expect_boundary_flip (cube r) (uniform β) (fun _ => true) fun σ => plusAt 0 (extend σ fun _ => false)).trans ?_
    unfold expect
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [plusAt_apply, extend, h0, dite_true]
    cases σ ⟨0, h0⟩ <;> simp
  rw [h1, plusMean_succ]
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [plusAt_apply, extend, h0, dite_true]
  cases σ ⟨0, h0⟩ <;> simp [spin]

/-! ### One site -/

theorem plusAt_mem (x : Site) (ξ : Site → Bool) : 0 ≤ plusAt x ξ ∧ plusAt x ξ ≤ 1 := by
  rw [plusAt_apply]
  split_ifs <;> norm_num

/-- The dynamics in a cube is close to its equilibrium after a time of the order `r^η log r`. -/
theorem evolution_mixing {β η A B : ℝ} {r : ℕ} (hη : 0 < η) (hr : 1 ≤ r) (hA : 1 ≤ A) (ξ : Site → Bool)
    (hent : ∀ f : Config (cube r) → ℝ, (∀ σ, 0 ≤ f σ) → entropy (isingMeasure (cube r) (uniform β) (fun _ => 0) ξ) f ≤
      A * (r : ℝ) ^ η * singleEnt (isingMeasure (cube r) (uniform β) (fun _ => 0) ξ) f)
    (hmin : ∀ σ, Real.exp (-(B * (r : ℝ) ^ 3)) ≤ isingMeasure (cube r) (uniform β) (fun _ => 0) ξ σ) {t : ℝ} (ht : 0 ≤ t)
    {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) :
    |evolution β (cube r) t F ξ - expect (isingMeasure (cube r) (uniform β) (fun _ => 0) ξ) fun σ => F (extend σ ξ)| ≤
      √(B * (r : ℝ) ^ 3 / 2) * Real.exp (-t / (2 * A * (r : ℝ) ^ η)) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 1 ≤ A * (r : ℝ) ^ η := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hr1 hη.le)
  have h2 := sharp_mixing (cube_nonempty r) (h4_isingMeasure_pos (uniform β) (fun _ => 0) ξ) (h4_isingMeasure_sum _ _ _ _) h1 hent hmin ht
    (F := fun σ => F (extend σ ξ)) (fun σ => hF _) fun x => ξ x
  rwa [heatBathSemigroup_eq_evolution β (cube_nonempty r) t F ξ, extend_restrict_self, ← mul_assoc] at h2

theorem limitEvolution_mem (β : ℝ) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) (ξ : Site → Bool) :
    0 ≤ limitEvolution β t F ξ ∧ limitEvolution β t F ξ ≤ 1 := by
  refine ⟨limitEvolution_nonneg β ht (fun ξ => (hF ξ).1) ξ, ?_⟩
  refine (le_abs_self _).trans (((limitEvolution β t F).norm_coe_le_norm ξ).trans ((norm_limitEvolution_le β ht F).trans ?_))
  exact (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ => abs_le.mpr ⟨by linarith [(hF ξ).1], (hF ξ).2⟩

theorem exists_plusMean_rate {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℕ, 1 ≤ r → plusMean criticalCoupling (r + 1) ≤ D * (r : ℝ) ^ (-(p / 2)) := by
  obtain ⟨C, hC⟩ := hplus
  obtain ⟨c, C', hc, h⟩ := hratio.ratio
  have hA1 := averages_pos hratio le_rfl
  refine ⟨|C| * √(cubeAverage 1 / c), by positivity, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hA := averages_pos hratio (by omega : 1 ≤ r + 1)
  have h1 := (h 1 (r + 1) le_rfl (by omega)).1
  rw [Nat.cast_one, div_one, le_div_iff₀ hA] at h1
  have hp : 0 < p := by linarith [hratio.one_lt]
  have h2 : (r : ℝ) ^ p ≤ ((r + 1 : ℕ) : ℝ) ^ p := Real.rpow_le_rpow hr0.le (by push_cast; linarith) hp.le
  have h3 : cubeAverage (r + 1) ≤ cubeAverage 1 / c * (r : ℝ) ^ (-p) := by
    rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc.le) hA.le
    linarith
  have h4 : √(cubeAverage (r + 1)) ≤ √(cubeAverage 1 / c) * (r : ℝ) ^ (-(p / 2)) := by
    refine (Real.sqrt_le_sqrt h3).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((r : ℝ) ^ (-p)), ← Real.rpow_mul hr0.le]
    congr 2
    ring
  calc plusMean criticalCoupling (r + 1) ≤ C * √(cubeAverage (r + 1)) := hC (r + 1) (by omega)
    _ ≤ |C| * √(cubeAverage (r + 1)) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
    _ ≤ |C| * (√(cubeAverage 1 / c) * (r : ℝ) ^ (-(p / 2))) := mul_le_mul_of_nonneg_left h4 (abs_nonneg C)
    _ = _ := by ring

/-- The influence of the initial configuration on one spin. -/
theorem exists_site_rate {p q η : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) (hη : 0 < η)
    (hfact : FactorizationExponent η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → ∀ x : Site,
      limitEvolution criticalCoupling t (plusAt x) (fun _ => true) - limitEvolution criticalCoupling t (plusAt x) (fun _ => false) ≤
        C * (Real.log t / t) ^ (p / (2 * η)) := by
  have hβ := criticalCoupling_nonneg
  obtain ⟨A₀, hA₀⟩ := hfact
  obtain ⟨B, hB, hmin⟩ := exists_min_prob hβ
  obtain ⟨D₀, hD₀, hD⟩ := exists_plusMean_rate hratio hplus
  set A := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  set D := 2 * √(B / 2) + D₀ with hDdef
  have hsq : 0 ≤ √(B / 2) := Real.sqrt_nonneg _
  obtain ⟨C, hC, hrate⟩ := exists_rate_constant (A := 2 * A) (D := D) hη (by linarith [hratio.one_lt] : 0 < p) (by linarith) (by positivity)
  refine ⟨C, hC, fun t ht x => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  rw [limitEvolution_plusAt_const criticalCoupling ht0 x true, limitEvolution_plusAt_const criticalCoupling ht0 x false]
  refine hrate t _ ht ?_ fun r hr => ?_
  · have h1 := (limitEvolution_mem criticalCoupling ht0 (plusAt_mem 0) fun _ => true).2
    have h2 := (limitEvolution_mem criticalCoupling ht0 (plusAt_mem 0) fun _ => false).1
    linarith
  · have hr1 : 1 ≤ r := by omega
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hent : ∀ ξ : Site → Bool, ∀ f : Config (cube r) → ℝ, (∀ σ, 0 ≤ f σ) →
        entropy (isingMeasure (cube r) (uniform criticalCoupling) (fun _ => 0) ξ) f ≤
          A * (r : ℝ) ^ η * singleEnt (isingMeasure (cube r) (uniform criticalCoupling) (fun _ => 0) ξ) f := fun ξ f hf => by
      refine (hA₀ r ξ hr f hf).trans (mul_le_mul_of_nonneg_right ?_ (singleEnt_nonneg (h4_isingMeasure_pos _ _ _) hf))
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h1 := abs_le.mp (evolution_mixing hη hr1 hA1 (fun _ => true) (hent _) (hmin r hr1 _) ht0 (plusAt_mem 0))
    have h2 := abs_le.mp (evolution_mixing hη hr1 hA1 (fun _ => false) (hent _) (hmin r hr1 _) ht0 (plusAt_mem 0))
    have h3 := limitEvolution_top_le hβ (cube r) ht0 (monotone_plusAt 0)
    have h4 := le_limitEvolution_bot hβ (cube r) ht0 (monotone_plusAt 0)
    have h5 := equilibrium_difference criticalCoupling r
    have h6 := hD r hr1
    have h7 : √(B * (r : ℝ) ^ 3 / 2) = √(B / 2) * (r : ℝ) ^ (3 / 2 : ℝ) := by
      rw [show B * (r : ℝ) ^ 3 / 2 = B / 2 * (r : ℝ) ^ 3 by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((r : ℝ) ^ 3),
        ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
    rw [h7] at h1 h2
    set E := Real.exp (-t / (2 * A * (r : ℝ) ^ η))
    set X := (r : ℝ) ^ (3 / 2 : ℝ)
    set Y := (r : ℝ) ^ (-(p / 2))
    have hXE : 0 ≤ X * E := by positivity
    have hY : 0 ≤ Y := by positivity
    have h8 : D * X * E = 2 * (√(B / 2) * X * E) + D₀ * (X * E) := by rw [hDdef]; ring
    have h9 : D * Y = 2 * (√(B / 2) * Y) + D₀ * Y := by rw [hDdef]; ring
    have h10 : 0 ≤ D₀ * (X * E) := by positivity
    have h11 : 0 ≤ √(B / 2) * Y := by positivity
    rw [h8, h9]
    linarith [h1.2, h2.1]

/-! ### Convergence to the Gibbs measure -/

variable {β : ℝ} {μ : ProbabilityMeasure (Site → Bool)}

theorem integral_limitEvolution (hμ : IsGibbsMeasure β μ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) :
    ∫ σ, limitEvolution β t F σ ∂(μ : Measure (Site → Bool)) = ∫ σ, F σ ∂(μ : Measure (Site → Bool)) := by
  have h := limitEvolution_reversible hμ ht 1 F
  rw [limitEvolution_one β ht] at h
  simpa using h

theorem integrable_coe (F : Observable) : Integrable F (μ : Measure (Site → Bool)) :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- If the initial configuration changes `P_t F` by at most `ε`, then `P_t F` is within `ε` of the mean of `F`. -/
theorem abs_sub_integral_le (hμ : IsGibbsMeasure β μ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) {ε : ℝ}
    (h : ∀ ξ ξ', |limitEvolution β t F ξ - limitEvolution β t F ξ'| ≤ ε) (ξ : Site → Bool) :
    |limitEvolution β t F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤ ε := by
  have h1 : limitEvolution β t F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool)) =
      ∫ σ, (limitEvolution β t F ξ - limitEvolution β t F σ) ∂(μ : Measure (Site → Bool)) := by
    rw [integral_sub (integrable_const _) (integrable_coe _), integral_limitEvolution hμ ht]
    simp
  rw [h1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε) (Eventually.of_forall fun σ => h ξ σ)).trans ?_
  simp

/-- The covariance in time is a mean square. -/
theorem covariance_eq_square (hμ : IsGibbsMeasure β μ) {s : ℝ} (hs : 0 ≤ s) (f : Observable) :
    ProbabilityTheory.covariance f (limitEvolution β (s + s) f) (μ : Measure (Site → Bool)) =
      ∫ σ, (limitEvolution β s f σ - ∫ τ, f τ ∂(μ : Measure (Site → Bool))) ^ 2 ∂(μ : Measure (Site → Bool)) := by
  set m := ∫ τ, f τ ∂(μ : Measure (Site → Bool)) with hm
  set h : Observable := f + (-m) • (1 : Observable) with hh
  have hP : ∀ t : ℝ, 0 ≤ t → limitEvolution β t h = limitEvolution β t f + (-m) • (1 : Observable) := fun t ht => by
    rw [hh, limitEvolution_add_apply β ht, limitEvolution_smul β ht, limitEvolution_one β ht]
  have hval : ∀ (g : Observable) (σ : Site → Bool), (g + (-m) • (1 : Observable)) σ = g σ - m := fun g σ => by
    simp [sub_eq_add_neg]
  have h1 := limitEvolution_reversible hμ hs h (limitEvolution β s h)
  rw [← limitEvolution_add β hs hs, hP _ (add_nonneg hs hs), hP _ hs] at h1
  unfold ProbabilityTheory.covariance
  rw [integral_limitEvolution hμ (add_nonneg hs hs), ← hm]
  simp only [hh, hval] at h1
  rw [h1]
  exact integral_congr_ae (Eventually.of_forall fun σ => by ring)

end CriticalGlauber
