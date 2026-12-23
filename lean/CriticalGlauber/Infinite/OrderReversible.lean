-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.PlusAt

/-!
# Reversibility of the dynamics in finite sets for a Gibbs measure

`meanFunctional μ` is the mean `G ↦ ∫ G dμ` as a bounded linear functional.  An operator `A` is `Reversible μ` if
`∫ F · A G dμ = ∫ A F · G dμ`.  This holds for the update of one spin if `μ` is a Gibbs measure, and it passes to sums,
powers and the exponential.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology MeasureTheory

theorem integrable_observable (μ : ProbabilityMeasure (Site → Bool)) (G : Observable) :
    Integrable G (μ : Measure (Site → Bool)) :=
  G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean with respect to `μ`. -/
noncomputable def meanFunctional (μ : ProbabilityMeasure (Site → Bool)) : Observable →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun G => ∫ σ, G σ ∂(μ : Measure (Site → Bool))
      map_add' := fun G H => integral_add (integrable_observable μ G) (integrable_observable μ H)
      map_smul' := fun c G => integral_const_mul c _ } 1
    fun G => by
      have h1 := norm_integral_le_of_norm_le_const (μ := (μ : Measure (Site → Bool)))
        (Eventually.of_forall fun σ => G.norm_coe_le_norm σ)
      rw [probReal_univ, mul_one] at h1
      rw [one_mul]
      exact h1

theorem meanFunctional_apply (μ : ProbabilityMeasure (Site → Bool)) (G : Observable) :
    meanFunctional μ G = ∫ σ, G σ ∂(μ : Measure (Site → Bool)) := rfl

/-- The operator `A` is symmetric for `∫ F G dμ`. -/
def Reversible (μ : ProbabilityMeasure (Site → Bool)) (A : Observable →L[ℝ] Observable) : Prop :=
  ∀ F G : Observable, meanFunctional μ (F * A G) = meanFunctional μ (A F * G)

/-! ### The update of one spin -/

/-- After the update at `x` the function does not depend on the spin at `x`. -/
theorem siteOp_update_self (β : ℝ) (x : Site) (G : Observable) (ξ : Site → Bool) (b : Bool) :
    siteOp β x G (Function.update ξ x b) = siteOp β x G ξ := by
  rw [siteOp_apply, siteOp_apply, plusProb_update β (self_notMem_neighbours x), Function.update_idem,
    Function.update_idem]

theorem siteOp_mul_siteOp (β : ℝ) (x : Site) (F G : Observable) :
    siteOp β x (F * siteOp β x G) = siteOp β x F * siteOp β x G := by
  ext ξ
  rw [siteOp_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply, siteOp_update_self,
    siteOp_update_self, siteOp_apply β x F]
  ring

/-- The equation of Dobrushin, Lanford and Ruelle for one site. -/
theorem meanFunctional_siteOp {β : ℝ} {μ : ProbabilityMeasure (Site → Bool)} (hμ : IsGibbsMeasure β μ) (x : Site)
    (H : Observable) : meanFunctional μ (siteOp β x H) = meanFunctional μ H :=
  hμ {x} H H.continuous.measurable ⟨‖H‖, fun σ => H.norm_coe_le_norm σ⟩

theorem reversible_siteOp {β : ℝ} {μ : ProbabilityMeasure (Site → Bool)} (hμ : IsGibbsMeasure β μ) (x : Site) :
    Reversible μ (siteOp β x) := by
  intro F G
  rw [← meanFunctional_siteOp hμ x (F * siteOp β x G), siteOp_mul_siteOp, mul_comm (siteOp β x F) G,
    ← meanFunctional_siteOp hμ x (G * siteOp β x F), siteOp_mul_siteOp, mul_comm]

/-! ### Sums, powers, the exponential -/

theorem Reversible.sum {μ : ProbabilityMeasure (Site → Bool)} {ι : Type*} (s : Finset ι)
    {A : ι → Observable →L[ℝ] Observable} (hA : ∀ k ∈ s, Reversible μ (A k)) : Reversible μ (∑ k ∈ s, A k) := by
  intro F G
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k hk => hA k hk F G

theorem Reversible.pow {μ : ProbabilityMeasure (Site → Bool)} {A : Observable →L[ℝ] Observable} (hA : Reversible μ A)
    (k : ℕ) : Reversible μ (A ^ k) := by
  induction k with
  | zero => exact fun F G => rfl
  | succ k ih =>
    intro F G
    rw [pow_succ' A, mul_apply_eq_comp, hA, ih, ← mul_apply_eq_comp, ← pow_succ, pow_succ']

theorem Reversible.exp {μ : ProbabilityMeasure (Site → Bool)} {A : Observable →L[ℝ] Observable} (hA : Reversible μ A)
    (t : ℝ) : Reversible μ (NormedSpace.exp (t • A)) := by
  intro F G
  have h1 := (meanFunctional μ).hasSum ((opExp_hasSum A t G).mul_left F)
  have h2 := (meanFunctional μ).hasSum ((opExp_hasSum A t F).mul_right G)
  refine h1.unique ?_
  convert h2 using 2 with k
  rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hA.pow k F G]

/-- **The dynamics in a finite set is reversible for every Gibbs measure.** -/
theorem reversible_evolution {β : ℝ} {μ : ProbabilityMeasure (Site → Bool)} (hμ : IsGibbsMeasure β μ) (Λ : Finset Site)
    (t : ℝ) : Reversible μ (evolution β Λ t) := by
  intro F G
  have h1 : Reversible μ (siteSum β Λ) := Reversible.sum Λ fun x _ => reversible_siteOp hμ x
  rw [evolution_apply, evolution_apply, mul_smul_comm, smul_mul_assoc, map_smul, map_smul, h1.exp t F G]

end CriticalGlauber
