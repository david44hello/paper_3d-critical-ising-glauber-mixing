-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic
public import CriticalGlauber.Defs.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence of the Poisson series and a Poissonization bound

* `heatBathSemigroup_summable_proof`: the Poisson series defining `heatBathSemigroup μ t f σ`
  converges for every weight function `μ`, every time `t`, every `f` and every `σ`.
  One heat-bath step multiplies the size of a function by at most a fixed constant `M`
  (built from the absolute values of the conditional weights), so the `k`-th term is at most
  a constant times `(|n t| M)^k / k!`, the term of an exponential series.
* `h7_poisson_bound`: if `|g k - a| ≤ 1` for all `k` and `|g k - a| ≤ 1/8` once `k ≥ B`, then the
  Poisson average of `g` with mean `z ≥ 2 (B + 16)` is within `1/4` of `a`.
  The Poisson weights sum to one, and `|g k - a| ≤ 1/8 + e^{B} e^{-k}` for every `k`; the
  second part averages to `e^{B - z + z/e} ≤ e^{-16} ≤ 1/8`.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

/-! ### The Poisson series converges -/

section Summable

variable {Λ : Finset Site}

/-- Dividing by a natural number does not increase the absolute value. -/
theorem h7_abs_div_natCast_le (a : ℝ) (n : ℕ) : |a / (n : ℝ)| ≤ |a| := by
  rw [abs_div, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · exact div_le_self (abs_nonneg a) (by exact_mod_cast hn)

/-- The growth constant is nonnegative. -/
theorem h7_stepConst_nonneg (μ : Config Λ → ℝ) :
    0 ≤ ∑ ρ : Config Λ, ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ| :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- One heat-bath step multiplies a uniform bound by at most the growth constant. -/
theorem h7_step_bound (μ : Config Λ → ℝ) (g : Config Λ → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ τ, |g τ| ≤ B) (σ : Config Λ) :
    |heatBathStep μ g σ| ≤
      (∑ ρ : Config Λ, ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ|) * B := by
  unfold heatBathStep expect
  calc |(∑ x ∈ Λ, ∑ τ, condMeasure μ {x} σ τ * g τ) / (Λ.card : ℝ)|
      ≤ |∑ x ∈ Λ, ∑ τ, condMeasure μ {x} σ τ * g τ| := h7_abs_div_natCast_le _ _
    _ ≤ ∑ x ∈ Λ, ∑ τ, |condMeasure μ {x} σ τ * g τ| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x ∈ Λ, ∑ τ, |condMeasure μ {x} σ τ| * B :=
        sum_le_sum fun _ _ => sum_le_sum fun τ _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB τ) (abs_nonneg _)
    _ = (∑ x ∈ Λ, ∑ τ, |condMeasure μ {x} σ τ|) * B := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm
    _ ≤ (∑ ρ : Config Λ, ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ|) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB0
        exact single_le_sum (f := fun ρ => ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ|)
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ σ)

/-- The `k`-th iterate of the heat-bath step grows at most geometrically. -/
theorem h7_iterate_bound (μ : Config Λ → ℝ) (f : Config Λ → ℝ) (k : ℕ) (σ : Config Λ) :
    |(heatBathStep μ)^[k] f σ| ≤
      (∑ ρ : Config Λ, ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ|) ^ k *
        ∑ τ : Config Λ, |f τ| := by
  have hM := h7_stepConst_nonneg μ
  have hS : 0 ≤ ∑ τ : Config Λ, |f τ| := sum_nonneg fun _ _ => abs_nonneg _
  induction k generalizing σ with
  | zero =>
    simpa using single_le_sum (f := fun τ => |f τ|) (fun _ _ => abs_nonneg _) (mem_univ σ)
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact h7_step_bound μ _ _ (mul_nonneg (pow_nonneg hM k) hS) ih σ

/-- The Poisson series defining `heatBathSemigroup` converges (absolutely), for every weight
function, time, function and configuration. -/
theorem heatBathSemigroup_summable_proof {Λ : Finset Site} (μ : Config Λ → ℝ) (t : ℝ)
    (f : Config Λ → ℝ) (σ : Config Λ) :
    Summable fun k : ℕ => Real.exp (-((Λ.card : ℝ) * t)) * ((Λ.card : ℝ) * t) ^ k /
      (k.factorial : ℝ) * (heatBathStep μ)^[k] f σ := by
  set M := ∑ ρ : Config Λ, ∑ x ∈ Λ, ∑ τ : Config Λ, |condMeasure μ {x} ρ τ| with hMdef
  set S := ∑ τ : Config Λ, |f τ| with hSdef
  set e := Real.exp (-((Λ.card : ℝ) * t)) with hedef
  set y := (Λ.card : ℝ) * t with hydef
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|y| * M)).mul_left (e * S)) fun k => ?_
  have he : 0 < e := Real.exp_pos _
  rw [Real.norm_eq_abs]
  calc |e * y ^ k / (k.factorial : ℝ) * (heatBathStep μ)^[k] f σ|
      = e * |y| ^ k / (k.factorial : ℝ) * |(heatBathStep μ)^[k] f σ| := by
        rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos he, Nat.abs_cast]
    _ ≤ e * |y| ^ k / (k.factorial : ℝ) * (M ^ k * S) :=
        mul_le_mul_of_nonneg_left (h7_iterate_bound μ f k σ) (by positivity)
    _ = e * S * ((|y| * M) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

end Summable

/-! ### A Poissonization bound -/

/-- The exponential series: `∑ x^k / k! = e^x`. -/
theorem h7_exp_tsum (x : ℝ) : ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The Poisson weights with mean `z`, twisted by `c^k`, form a summable sequence. -/
theorem h7_poisson_geom_summable (z c : ℝ) :
    Summable fun k : ℕ => Real.exp (-z) * z ^ k / (k.factorial : ℝ) * c ^ k := by
  have hfun : (fun k : ℕ => Real.exp (-z) * z ^ k / (k.factorial : ℝ) * c ^ k) =
      fun k : ℕ => Real.exp (-z) * ((z * c) ^ k / (k.factorial : ℝ)) := by
    funext k; rw [mul_pow]; ring
  rw [hfun]
  exact (Real.summable_pow_div_factorial (z * c)).mul_left _

/-- The Poisson weights twisted by `c^k` sum to `e^{-z} e^{z c}`. -/
theorem h7_poisson_geom_tsum (z c : ℝ) :
    ∑' k : ℕ, Real.exp (-z) * z ^ k / (k.factorial : ℝ) * c ^ k =
      Real.exp (-z) * Real.exp (z * c) := by
  have hfun : (fun k : ℕ => Real.exp (-z) * z ^ k / (k.factorial : ℝ) * c ^ k) =
      fun k : ℕ => Real.exp (-z) * ((z * c) ^ k / (k.factorial : ℝ)) := by
    funext k; rw [mul_pow]; ring
  rw [hfun, tsum_mul_left, h7_exp_tsum]

/-- The Poisson weights with mean `z` form a summable sequence. -/
theorem h7_poisson_summable (z : ℝ) :
    Summable fun k : ℕ => Real.exp (-z) * z ^ k / (k.factorial : ℝ) := by
  simpa using h7_poisson_geom_summable z 1

/-- The Poisson weights with mean `z` sum to one. -/
theorem h7_poisson_tsum (z : ℝ) :
    ∑' k : ℕ, Real.exp (-z) * z ^ k / (k.factorial : ℝ) = 1 := by
  have h := h7_poisson_geom_tsum z 1
  simp only [one_pow, mul_one] at h
  rw [h, ← Real.exp_add]; simp

/-- `e^{-1} ≤ 1/2`. -/
theorem h7_exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have h2 : (1 : ℝ) + 1 ≤ Real.exp 1 := Real.add_one_le_exp 1
  have h3 := Real.exp_pos (-1)
  nlinarith

/-- `e^{-16} ≤ 1/8`. -/
theorem h7_exp_neg_sixteen_le : Real.exp (-16) ≤ 1 / 8 := by
  have h1 : Real.exp (-16) * Real.exp 16 = 1 := by rw [← Real.exp_add]; simp
  have h2 : (16 : ℝ) + 1 ≤ Real.exp 16 := Real.add_one_le_exp 16
  have h3 := Real.exp_pos (-16)
  nlinarith

/-- A deviation that is at most `1` everywhere and at most `1/8` from `B` on is at most
`1/8 + e^{B} (e^{-1})^k` at every `k`. -/
theorem h7_dev_le (B a : ℝ) (g : ℕ → ℝ) (hbound : ∀ k, |g k - a| ≤ 1)
    (hmix : ∀ k : ℕ, B ≤ (k : ℝ) → |g k - a| ≤ 1 / 8) (k : ℕ) :
    |g k - a| ≤ 1 / 8 + Real.exp B * Real.exp (-1) ^ k := by
  by_cases hk : B ≤ (k : ℝ)
  · exact (hmix k hk).trans (le_add_of_nonneg_right (by positivity))
  · push Not at hk
    have h1 : 1 ≤ Real.exp B * Real.exp (-1) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    linarith [hbound k]

/-- Poissonization: if `|g k - a| ≤ 1` for all `k` and `|g k - a| ≤ 1/8` for `k ≥ B`, then the
Poisson average of `g` with mean `z ≥ 2 (B + 16)` lies within `1/4` of `a`. -/
theorem h7_poisson_bound (z B a : ℝ) (hz : 0 ≤ z) (hb : 2 * (B + 16) ≤ z)
    (g : ℕ → ℝ) (hbound : ∀ k, |g k - a| ≤ 1)
    (hmix : ∀ k : ℕ, B ≤ (k : ℝ) → |g k - a| ≤ 1 / 8) :
    |(∑' k : ℕ, Real.exp (-z) * z ^ k / (k.factorial : ℝ) * g k) - a| ≤ 1 / 4 := by
  set p : ℕ → ℝ := fun k => Real.exp (-z) * z ^ k / (k.factorial : ℝ) with hpdef
  set c := Real.exp (-1) with hcdef
  have hp0 : ∀ k, 0 ≤ p k := fun k => by positivity
  have hps : Summable p := h7_poisson_summable z
  have hpc : Summable fun k => p k * c ^ k := h7_poisson_geom_summable z c
  have hg_bdd : ∀ k, |g k| ≤ |a| + 1 := fun k => by
    have := abs_sub_abs_le_abs_sub (g k) a
    linarith [hbound k]
  have hpg : Summable fun k => p k * g k :=
    Summable.of_norm_bounded (hps.mul_right (|a| + 1)) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 k)]
      exact mul_le_mul_of_nonneg_left (hg_bdd k) (hp0 k)
  have hkey : (∑' k, p k * g k) - a = ∑' k, p k * (g k - a) := by
    have hsub : ∑' k, p k * (g k - a) = ∑' k, p k * g k - ∑' k, p k * a := by
      simp_rw [mul_sub]; exact hpg.tsum_sub (hps.mul_right a)
    rw [hsub, tsum_mul_right, h7_poisson_tsum, one_mul]
  have hq : Summable fun k => p k * (1 / 8 + Real.exp B * c ^ k) := by
    have hfun : (fun k => p k * (1 / 8 + Real.exp B * c ^ k)) =
        fun k => p k * (1 / 8) + Real.exp B * (p k * c ^ k) := by
      funext k; ring
    rw [hfun]
    exact (hps.mul_right _).add (hpc.mul_left _)
  have hle : ∀ k, |p k * (g k - a)| ≤ p k * (1 / 8 + Real.exp B * c ^ k) := fun k => by
    rw [abs_mul, abs_of_nonneg (hp0 k)]
    exact mul_le_mul_of_nonneg_left (h7_dev_le B a g hbound hmix k) (hp0 k)
  have habs : Summable fun k => |p k * (g k - a)| :=
    Summable.of_nonneg_of_le (fun k => abs_nonneg _) hle hq
  have hval : ∑' k, p k * (1 / 8 + Real.exp B * c ^ k) =
      1 / 8 + Real.exp B * (Real.exp (-z) * Real.exp (z * c)) := by
    have hfun : (fun k => p k * (1 / 8 + Real.exp B * c ^ k)) =
        fun k => p k * (1 / 8) + Real.exp B * (p k * c ^ k) := by
      funext k; ring
    rw [hfun, (hps.mul_right _).tsum_add (hpc.mul_left _), tsum_mul_right, tsum_mul_left,
      h7_poisson_tsum, h7_poisson_geom_tsum, one_mul]
  have hc : c ≤ 1 / 2 := h7_exp_neg_one_le
  have hzc : z * c ≤ z * (1 / 2) := mul_le_mul_of_nonneg_left hc hz
  have hexp : Real.exp B * (Real.exp (-z) * Real.exp (z * c)) ≤ 1 / 8 := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith)).trans h7_exp_neg_sixteen_le
  rw [show (∑' k : ℕ, Real.exp (-z) * z ^ k / (k.factorial : ℝ) * g k) = ∑' k, p k * g k from rfl,
    hkey]
  have hnorm : Summable fun k => ‖p k * (g k - a)‖ := by
    simp only [Real.norm_eq_abs]; exact habs
  have htri : ‖∑' k, p k * (g k - a)‖ ≤ ∑' k, ‖p k * (g k - a)‖ := norm_tsum_le_tsum_norm hnorm
  simp only [Real.norm_eq_abs] at htri
  calc |∑' k, p k * (g k - a)| ≤ ∑' k, |p k * (g k - a)| := htri
    _ ≤ ∑' k, p k * (1 / 8 + Real.exp B * c ^ k) := Summable.tsum_le_tsum hle habs hq
    _ = 1 / 8 + Real.exp B * (Real.exp (-z) * Real.exp (z * c)) := hval
    _ ≤ 1 / 4 := by linarith

end CriticalGlauber
