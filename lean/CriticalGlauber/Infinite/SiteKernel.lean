-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions

/-!
# The heat-bath update of one spin on the infinite lattice

For a site `x` and a function `F` of the spins, `kernelMean β {x} F ξ` is the mean of `F` after the spin at `x` is
drawn again, given the other spins of `ξ`.

* `kernelMean_single`: it equals `p F(ξ with + at x) + (1 - p) F(ξ with - at x)`, where `p = plusProb β x ξ` is
  `e^{β m} / (e^{β m} + e^{-β m})` and `m = neighbourSum x ξ` is the sum of the six neighbouring spins.
* `plusProb_update`: `p` does not change with the spins at sites that are not neighbours of `x`.
* `continuous_kernelMean_single`: the update keeps continuous functions continuous.
* `monotone_kernelMean_single`: for `β ≥ 0` it keeps increasing functions increasing.
-/

@[expose] public section

namespace CriticalGlauber

/-! ### The probability of a plus spin -/

/-- The sum of the spins of the six neighbours of `x`. -/
def neighbourSum (x : Site) (ξ : Site → Bool) : ℝ :=
  ∑ i : Fin 3, (spin (ξ (x + unitVec i)) + spin (ξ (x - unitVec i)))

/-- The probability of a plus spin at `x`, given the spins of its neighbours. -/
noncomputable def plusProb (β : ℝ) (x : Site) (ξ : Site → Bool) : ℝ :=
  Real.exp (β * neighbourSum x ξ) / (Real.exp (β * neighbourSum x ξ) + Real.exp (-(β * neighbourSum x ξ)))

/-- The six neighbours of `x`. -/
def neighbours (x : Site) : Finset Site :=
  (Finset.univ.image fun i : Fin 3 => x + unitVec i) ∪ Finset.univ.image fun i : Fin 3 => x - unitVec i

theorem unitVec_ne_zero (i : Fin 3) : unitVec i ≠ 0 := by
  intro hi
  have h1 := congrFun hi i
  simp [unitVec] at h1

theorem plusProb_pos (β : ℝ) (x : Site) (ξ : Site → Bool) : 0 < plusProb β x ξ := by
  unfold plusProb
  positivity

theorem plusProb_lt_one (β : ℝ) (x : Site) (ξ : Site → Bool) : plusProb β x ξ < 1 := by
  unfold plusProb
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-(β * neighbourSum x ξ))]

/-- The probability of a plus spin at `x` does not depend on the spin at a site that is not a neighbour of `x`. -/
theorem plusProb_update (β : ℝ) {x y : Site} (hy : y ∉ neighbours x) (ξ : Site → Bool) (b : Bool) :
    plusProb β x (Function.update ξ y b) = plusProb β x ξ := by
  have hsum : neighbourSum x (Function.update ξ y b) = neighbourSum x ξ := by
    simp only [neighbours, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hy
    unfold neighbourSum
    exact Finset.sum_congr rfl fun i _ => by
      rw [Function.update_of_ne (hy.1 i), Function.update_of_ne (hy.2 i)]
  unfold plusProb
  rw [hsum]

theorem self_notMem_neighbours (x : Site) : x ∉ neighbours x := by
  simp [neighbours, unitVec_ne_zero]

theorem card_neighbours_le (x : Site) : (neighbours x).card ≤ 6 := by
  unfold neighbours
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun i => x + unitVec i)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun i => x - unitVec i)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

theorem continuous_spin : Continuous spin := continuous_of_discreteTopology

theorem continuous_neighbourSum (x : Site) : Continuous (neighbourSum x) := by
  unfold neighbourSum
  exact continuous_finsetSum _ fun i _ =>
    (continuous_spin.comp (continuous_apply _)).add (continuous_spin.comp (continuous_apply _))

theorem continuous_plusProb (β : ℝ) (x : Site) : Continuous (plusProb β x) := by
  have h1 : Continuous fun ξ => β * neighbourSum x ξ := continuous_const.mul (continuous_neighbourSum x)
  unfold plusProb
  exact (Real.continuous_exp.comp h1).div ((Real.continuous_exp.comp h1).add (Real.continuous_exp.comp h1.neg))
    fun ξ => by positivity

/-! ### The formula for the update -/

/-- A sum over the two configurations of a single site. -/
theorem sum_config_single (x : Site) (g : Config {x} → ℝ) :
    ∑ σ, g σ = g (fun _ => true) + g (fun _ => false) := by
  rw [← (Equiv.funUnique ({x} : Finset Site) Bool).symm.sum_comp g, Fintype.sum_bool]
  rfl

theorem extend_single (x : Site) (b : Bool) (ξ : Site → Bool) :
    extend (Λ := {x}) (fun _ => b) ξ = Function.update ξ x b := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp [extend]
  · simp [extend, hy]

/-- The energy of the spin `b` at `x`. -/
theorem isingEnergy_single (β : ℝ) (x : Site) (ξ : Site → Bool) (b : Bool) :
    isingEnergy {x} (uniform β) (fun _ => 0) ξ (fun _ => b) = spin b * (β * neighbourSum x ξ) := by
  have hbase : ∀ i : Fin 3, edgeBases {x} i = {x, x - unitVec i} := fun i => by
    unfold edgeBases
    rw [Finset.image_singleton, ← Finset.insert_eq]
  have hne : ∀ i : Fin 3, x ≠ x - unitVec i := fun i hi =>
    unitVec_ne_zero i (sub_eq_self.1 hi.symm)
  have hne' : ∀ i : Fin 3, x + unitVec i ≠ x := fun i => by simp [unitVec_ne_zero]
  unfold isingEnergy neighbourSum
  rw [extend_single]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbase, Finset.sum_pair (hne i), sub_add_cancel, Function.update_self, Function.update_of_ne (hne' i),
    Function.update_of_ne (hne i).symm]
  unfold uniform
  ring

/-- **The heat-bath update of one spin.** -/
theorem kernelMean_single (β : ℝ) (x : Site) (F : (Site → Bool) → ℝ) (ξ : Site → Bool) :
    kernelMean β {x} F ξ =
      plusProb β x ξ * F (Function.update ξ x true) + (1 - plusProb β x ξ) * F (Function.update ξ x false) := by
  unfold kernelMean expect
  rw [sum_config_single]
  beta_reduce
  rw [extend_single, extend_single]
  unfold isingMeasure isingWeight
  rw [sum_config_single, isingEnergy_single, isingEnergy_single]
  unfold plusProb
  have h1 : spin true = 1 := by simp [spin]
  have h2 : spin false = -1 := by simp [spin]
  rw [h1, h2, one_mul, neg_one_mul]
  have h3 : Real.exp (β * neighbourSum x ξ) + Real.exp (-(β * neighbourSum x ξ)) ≠ 0 := by positivity
  field_simp
  ring

/-- The update of one spin keeps continuous functions continuous. -/
theorem continuous_kernelMean_single (β : ℝ) (x : Site) {F : (Site → Bool) → ℝ} (hF : Continuous F) :
    Continuous (kernelMean β {x} F) := by
  have hcopy : ∀ b : Bool, Continuous fun ξ : Site → Bool => F (Function.update ξ x b) := fun b =>
    hF.comp (continuous_id.update x continuous_const)
  have heq : kernelMean β {x} F = fun ξ =>
      plusProb β x ξ * F (Function.update ξ x true) + (1 - plusProb β x ξ) * F (Function.update ξ x false) :=
    funext (kernelMean_single β x F)
  rw [heq]
  exact ((continuous_plusProb β x).mul (hcopy true)).add
    ((continuous_const.sub (continuous_plusProb β x)).mul (hcopy false))

/-! ### Monotonicity -/

theorem monotone_spin : Monotone spin := by
  intro a b hab
  revert hab
  cases a <;> cases b <;> simp [spin]

theorem monotone_neighbourSum (x : Site) : Monotone (neighbourSum x) := fun _ _ hξ =>
  Finset.sum_le_sum fun _ _ => add_le_add (monotone_spin (hξ _)) (monotone_spin (hξ _))

/-- For `β ≥ 0` the probability of a plus spin increases with the neighbouring spins. -/
theorem monotone_plusProb {β : ℝ} (hβ : 0 ≤ β) (x : Site) : Monotone (plusProb β x) := by
  intro ξ ζ hξ
  have h1 : β * neighbourSum x ξ ≤ β * neighbourSum x ζ :=
    mul_le_mul_of_nonneg_left (monotone_neighbourSum x hξ) hβ
  unfold plusProb
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  refine add_le_add (le_of_eq (by rw [add_comm])) (Real.exp_le_exp.2 ?_)
  linarith

/-- **For `β ≥ 0` the update of one spin keeps increasing functions increasing.** -/
theorem monotone_kernelMean_single {β : ℝ} (hβ : 0 ≤ β) (x : Site) {F : (Site → Bool) → ℝ} (hF : Monotone F) :
    Monotone (kernelMean β {x} F) := by
  intro ξ ζ hξ
  rw [kernelMean_single, kernelMean_single]
  have hp := monotone_plusProb hβ x hξ
  have hp0 := plusProb_pos β x ξ
  have hp1 := plusProb_lt_one β x ξ
  have htrue : F (Function.update ξ x true) ≤ F (Function.update ζ x true) :=
    hF (update_le_update_iff.2 ⟨le_rfl, fun y _ => hξ y⟩)
  have hfalse : F (Function.update ξ x false) ≤ F (Function.update ζ x false) :=
    hF (update_le_update_iff.2 ⟨le_rfl, fun y _ => hξ y⟩)
  have hflip : F (Function.update ζ x false) ≤ F (Function.update ζ x true) :=
    hF (update_le_update_iff.2 ⟨Bool.false_le _, fun y _ => le_rfl⟩)
  nlinarith [mul_le_mul_of_nonneg_left htrue hp0.le, mul_le_mul_of_nonneg_left hfalse (sub_nonneg.2 hp1.le),
    mul_le_mul_of_nonneg_right hp (sub_nonneg.2 hflip)]

end CriticalGlauber
