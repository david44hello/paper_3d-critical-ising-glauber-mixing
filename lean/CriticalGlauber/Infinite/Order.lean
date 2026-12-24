-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.OrderCompare
public import CriticalGlauber.Infinite.OrderReversible

/-!
# Order, positivity and reversibility of the dynamics on `ℤ³`
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

theorem limitEvolution_nonneg (β : ℝ) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ) (ξ : Site → Bool) :
    0 ≤ limitEvolution β t F ξ :=
  ge_of_tendsto (tendsto_evolution_apply β ht F ξ) (Eventually.of_forall fun n => evolution_nonneg β (cube n) ht hF ξ)

theorem limitEvolution_add_apply (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (F G : Observable) :
    limitEvolution β t (F + G) = limitEvolution β t F + limitEvolution β t G := by
  refine tendsto_nhds_unique (tendsto_evolution β ht (F + G)) ?_
  refine ((tendsto_evolution β ht F).add (tendsto_evolution β ht G)).congr fun n => ?_
  rw [map_add]

theorem limitEvolution_smul (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) (F : Observable) :
    limitEvolution β t (c • F) = c • limitEvolution β t F := by
  refine tendsto_nhds_unique (tendsto_evolution β ht (c • F)) ?_
  refine ((tendsto_evolution β ht F).const_smul c).congr fun n => ?_
  rw [map_smul]

theorem limitEvolution_one (β : ℝ) {t : ℝ} (ht : 0 ≤ t) : limitEvolution β t 1 = 1 := by
  refine tendsto_nhds_unique (tendsto_evolution β ht 1) (tendsto_const_nhds.congr fun n => ?_)
  rw [evolution_one]

/-- The dynamics at the time `t ≥ 0` as a linear map. -/
noncomputable def limitEvolutionLinear (β : ℝ) {t : ℝ} (ht : 0 ≤ t) : Observable →ₗ[ℝ] Observable where
  toFun := limitEvolution β t
  map_add' := limitEvolution_add_apply β ht
  map_smul' := limitEvolution_smul β ht

theorem limitEvolution_sum {ι : Type*} (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : Finset ι) (F : ι → Observable) :
    limitEvolution β t (∑ k ∈ s, F k) = ∑ k ∈ s, limitEvolution β t (F k) :=
  map_sum (limitEvolutionLinear β ht) F s

/-- The law of the dynamics at time `t` from the initial configuration `ξ`. -/
theorem exists_law (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (ξ : Site → Bool) :
    ∃ ν : ProbabilityMeasure (Site → Bool), ∀ F : Observable, limitEvolution β t F ξ = ∫ σ, F σ ∂(ν : Measure (Site → Bool)) := by
  let P : CompactlySupportedContinuousMap (Site → Bool) ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun F => limitEvolution β t F.toContinuousMap ξ
      map_add' := fun F G => congrArg (fun H : Observable => H ξ)
        (limitEvolution_add_apply β ht F.toContinuousMap G.toContinuousMap)
      map_smul' := fun c F => congrArg (fun H : Observable => H ξ) (limitEvolution_smul β ht c F.toContinuousMap) }
    fun F hF => limitEvolution_nonneg β ht (fun σ => hF σ) ξ
  have hmean : ∀ F : Observable, limitEvolution β t F ξ = ∫ σ, F σ ∂(RealRMK.rieszMeasure P) := fun F =>
    (RealRMK.integral_rieszMeasure P ⟨F, HasCompactSupport.of_compactSpace F⟩).symm
  have hone : (RealRMK.rieszMeasure P).real Set.univ = 1 := by
    have h1 := hmean 1
    rw [limitEvolution_one β ht] at h1
    simpa using h1.symm
  have hprob : IsProbabilityMeasure (RealRMK.rieszMeasure P) :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 hone⟩
  exact ⟨⟨RealRMK.rieszMeasure P, hprob⟩, hmean⟩

theorem monotone_evolution {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : Monotone F) :
    Monotone (evolution β Λ t F) := fun _ _ hσ =>
  evolution_le_evolution hβ ht hF ⟨hσ, fun _ hx hx' => absurd hx hx', fun _ hx hx' => absurd hx hx'⟩

theorem monotone_limitEvolution {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : Monotone F) :
    Monotone (limitEvolution β t F) := fun σ τ hσ =>
  le_of_tendsto_of_tendsto' (tendsto_evolution_apply β ht F σ) (tendsto_evolution_apply β ht F τ) fun n =>
    monotone_evolution hβ (cube n) ht hF hσ

/-- From the plus configuration the dynamics on `ℤ³` stays below the dynamics in `Λ` with plus spins frozen outside. -/
theorem limitEvolution_top_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : Monotone F) :
    limitEvolution β t F (fun _ => true) ≤ evolution β Λ t F fun _ => true := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube Λ
  refine le_of_tendsto (tendsto_evolution_apply β ht F _) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact evolution_le_evolution hβ ht hF ⟨le_rfl, fun _ _ _ => rfl, fun _ hx hx' => absurd (hn₀ n hn hx) hx'⟩

theorem le_limitEvolution_bot {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : Monotone F) :
    evolution β Λ t F (fun _ => false) ≤ limitEvolution β t F fun _ => false := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube Λ
  refine ge_of_tendsto (tendsto_evolution_apply β ht F _) ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact evolution_le_evolution hβ ht hF ⟨le_rfl, fun _ hx hx' => absurd (hn₀ n hn hx) hx', fun _ _ _ => rfl⟩

/-! ### The influence of the initial configuration -/

theorem monotone_plusAt (x : Site) : Monotone (plusAt x) := by
  intro ξ ζ hξ
  have h1 := hξ x
  rw [plusAt_apply, plusAt_apply]
  revert h1
  cases ξ x <;> cases ζ x <;> simp

/-- If `G` is a function of the spins in `S` and its values differ by at most `1`, then `G` plus the number of the plus
spins in `S` is increasing. -/
theorem monotone_sum_plusAt_add {S : Finset Site} {G : Observable}
    (hG : _root_.DependsOn (G : (Site → Bool) → ℝ) (S : Set Site)) (hosc : ∀ ξ ζ, G ξ - G ζ ≤ 1) :
    Monotone (∑ x ∈ S, plusAt x + G) := by
  intro ξ ζ hξ
  rw [ContinuousMap.add_apply, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.sum_apply]
  by_cases heq : ∀ x ∈ S, ξ x = ζ x
  · rw [hG heq]
    exact add_le_add (Finset.sum_le_sum fun x _ => monotone_plusAt x hξ) le_rfl
  · push Not at heq
    obtain ⟨x, hxS, hx⟩ := heq
    have hflip : plusAt x ξ + 1 ≤ plusAt x ζ := by
      have h1 := hξ x
      rw [plusAt_apply, plusAt_apply]
      revert h1 hx
      cases ξ x <;> cases ζ x <;> simp
    have hrest : ∑ y ∈ S.erase x, plusAt y ξ ≤ ∑ y ∈ S.erase x, plusAt y ζ :=
      Finset.sum_le_sum fun y _ => monotone_plusAt y hξ
    rw [← Finset.add_sum_erase S _ hxS, ← Finset.add_sum_erase S _ hxS]
    linarith [hosc ζ ξ, hosc ξ ζ]

theorem limitEvolution_sub_le {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) {S : Finset Site} {F : Observable}
    (hF : _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site)) (h01 : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) (ξ ξ' : Site → Bool) :
    limitEvolution β t F ξ - limitEvolution β t F ξ' ≤
      2 * ∑ x ∈ S, (limitEvolution β t (plusAt x) (fun _ => true) - limitEvolution β t (plusAt x) fun _ => false) := by
  have hsum : ∀ ζ, limitEvolution β t (∑ x ∈ S, plusAt x) ζ = ∑ x ∈ S, limitEvolution β t (plusAt x) ζ := fun ζ => by
    rw [limitEvolution_sum β ht, ContinuousMap.sum_apply]
  have hH : Monotone (∑ x ∈ S, plusAt x : Observable) := fun σ τ hσ => by
    rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply]
    exact Finset.sum_le_sum fun x _ => monotone_plusAt x hσ
  have hplus : Monotone (∑ x ∈ S, plusAt x + F) :=
    monotone_sum_plusAt_add hF fun σ τ => by linarith [(h01 σ).2, (h01 τ).1]
  have hminus : Monotone (∑ x ∈ S, plusAt x + (-1 : ℝ) • F) := by
    refine monotone_sum_plusAt_add (fun σ τ hσ => ?_) fun σ τ => ?_
    · rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, hF hσ]
    · rw [ContinuousMap.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
      linarith [(h01 σ).1, (h01 τ).2]
  have hle : ∀ σ : Site → Bool, σ ≤ fun _ => true := fun σ x => Bool.le_true _
  have hge : ∀ σ : Site → Bool, (fun _ => false) ≤ σ := fun σ x => Bool.false_le _
  have h1 := monotone_limitEvolution hβ ht hplus (hle ξ)
  have h2 := monotone_limitEvolution hβ ht hminus (hle ξ')
  have h3 := monotone_limitEvolution hβ ht hH (hge ξ)
  have h4 := monotone_limitEvolution hβ ht hH (hge ξ')
  simp only [limitEvolution_add_apply β ht, limitEvolution_smul β ht, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul] at h1 h2
  rw [Finset.sum_sub_distrib, ← hsum, ← hsum]
  linarith

/-- The influence of the initial configuration on a function of the spins in `S`. -/
theorem abs_limitEvolution_sub_le {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) {S : Finset Site} {F : Observable}
    (hF : _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site)) (h01 : ∀ ξ, 0 ≤ F ξ ∧ F ξ ≤ 1) (ξ ξ' : Site → Bool) :
    |limitEvolution β t F ξ - limitEvolution β t F ξ'| ≤
      2 * ∑ x ∈ S, (limitEvolution β t (plusAt x) (fun _ => true) - limitEvolution β t (plusAt x) fun _ => false) :=
  abs_sub_le_iff.2 ⟨limitEvolution_sub_le hβ ht hF h01 ξ ξ', limitEvolution_sub_le hβ ht hF h01 ξ' ξ⟩

/-- The dynamics is reversible for every Gibbs measure. -/
theorem limitEvolution_reversible {β : ℝ} {μ : ProbabilityMeasure (Site → Bool)} (hμ : IsGibbsMeasure β μ) {t : ℝ} (ht : 0 ≤ t)
    (F G : Observable) : ∫ σ, F σ * limitEvolution β t G σ ∂(μ : Measure (Site → Bool)) =
      ∫ σ, limitEvolution β t F σ * G σ ∂(μ : Measure (Site → Bool)) := by
  have h1 := ((meanFunctional μ).continuous.tendsto _).comp ((tendsto_evolution β ht G).const_mul F)
  have h2 := ((meanFunctional μ).continuous.tendsto _).comp ((tendsto_evolution β ht F).mul_const G)
  exact tendsto_nhds_unique h1 (h2.congr fun n => (reversible_evolution hμ (cube n) t F G).symm)

end CriticalGlauber
