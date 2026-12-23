-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

/-!
# Doeblin bound on maximal correlation

Let `p` be the joint law of a pair `(X, Y)` on finite sets, with marginals
`p_X x = ∑_y p x y` and `p_Y y = ∑_x p x y`, and assume the Doeblin condition
`p ≥ θ p_X ⊗ p_Y` with `θ = e^{-K}`, `K ≥ 0`.

* `lem_3_1_condExp_proof`: for every `g` with `E g(Y) = 0`, the conditional expectation
  `E[g(Y) | X]` has squared `L²` norm at most `(1 - θ)² ‖g‖₂²`.
* `lem_3_1_maxCorr_proof`: for centred `φ(X)` and `ψ(Y)`,
  `E[φ(X) ψ(Y)] ≤ (1 - θ) ‖φ‖₂ ‖ψ‖₂`.

The proof of the first claim writes, for each `x`, `r x y = p x y - θ p_X x p_Y y ≥ 0`. Since
`g` is centred, `∑_y p x y g y = ∑_y r x y g y`, and the weighted Cauchy–Schwarz inequality
gives `(∑_y r x y g y)² ≤ (∑_y r x y) (∑_y r x y g y²)` with `∑_y r x y = (1 - θ) p_X x`.
Summing over `x` gives `∑_x ∑_y r x y g y² = (1 - θ) ∑_y p_Y y g y²`. The second claim follows
from the first by one more Cauchy–Schwarz inequality over `x`.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

section Doeblin

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Weighted Cauchy–Schwarz: `(∑ r g)² ≤ (∑ r) (∑ r g²)` for nonnegative weights `r`. -/
theorem h1_weighted_cs {ι : Type*} (s : Finset ι) (r g : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i * g i) ^ 2 ≤ (∑ i ∈ s, r i) * ∑ i ∈ s, r i * g i ^ 2 :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hr
    (fun i hi => mul_nonneg (hr i hi) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))

omit [Fintype α] in
/-- If a row of a nonnegative array sums to zero, every entry of that row is zero. -/
theorem h1_row_zero (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y) (x : α)
    (hx : ∑ y, p x y = 0) (y : β) : p x y = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hp x y)).1 hx y (Finset.mem_univ y)

/-- The bound for a single row `x`:
`(∑_y p x y g y)² / p_X x ≤ (1 - θ) ∑_y (p x y - θ p_X x p_Y y) g y²`. -/
theorem h1_row_bound (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (θ : ℝ) (hθ : θ ≤ 1)
    (hdens : ∀ x y, θ * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (g : β → ℝ) (hg : ∑ y, (∑ x, p x y) * g y = 0) (x : α) :
    (∑ y, p x y * g y) ^ 2 / ∑ y, p x y ≤
      (1 - θ) * ∑ y, (p x y - θ * ((∑ y', p x y') * ∑ x', p x' y)) * g y ^ 2 := by
  set P : ℝ := ∑ y, p x y with hP
  have hQ1 : ∑ y, ∑ x', p x' y = 1 := by rw [Finset.sum_comm]; exact hp1
  have hr : ∀ y ∈ (Finset.univ : Finset β), 0 ≤ p x y - θ * (P * ∑ x', p x' y) :=
    fun y _ => sub_nonneg.2 (hdens x y)
  have hS : 0 ≤ ∑ y, (p x y - θ * (P * ∑ x', p x' y)) * g y ^ 2 :=
    Finset.sum_nonneg fun y hy => mul_nonneg (hr y hy) (sq_nonneg _)
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun y _ => hp x y
  rcases hP0.eq_or_lt with hPz | hPpos
  · have hzero : (∑ y, p x y * g y) ^ 2 / P = 0 := by rw [← hPz, div_zero]
    rw [hzero]
    exact mul_nonneg (sub_nonneg.2 hθ) hS
  have hsum_r : ∑ y, (p x y - θ * (P * ∑ x', p x' y)) = (1 - θ) * P := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ1, ← hP]
    ring
  have hsum_rg : ∑ y, (p x y - θ * (P * ∑ x', p x' y)) * g y = ∑ y, p x y * g y := by
    have hcen : ∑ y, θ * (P * ∑ x', p x' y) * g y = 0 := by
      have : ∑ y, θ * (P * ∑ x', p x' y) * g y = θ * P * ∑ y, (∑ x', p x' y) * g y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [this, hg, mul_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, hcen, sub_zero]
  rw [div_le_iff₀ hPpos, ← hsum_rg]
  calc (∑ y, (p x y - θ * (P * ∑ x', p x' y)) * g y) ^ 2
      ≤ (∑ y, (p x y - θ * (P * ∑ x', p x' y))) *
          ∑ y, (p x y - θ * (P * ∑ x', p x' y)) * g y ^ 2 :=
        h1_weighted_cs _ _ _ hr
    _ = (1 - θ) * (∑ y, (p x y - θ * (P * ∑ x', p x' y)) * g y ^ 2) * P := by
        rw [hsum_r]; ring

/-- Summing the remainder weights over `x`:
`∑_x ∑_y (p x y - θ p_X x p_Y y) g y² = (1 - θ) ∑_y p_Y y g y²`. -/
theorem h1_sum_remainder (p : α → β → ℝ) (hp1 : ∑ x, ∑ y, p x y = 1) (θ : ℝ) (g : β → ℝ) :
    ∑ x, ∑ y, (p x y - θ * ((∑ y', p x y') * ∑ x', p x' y)) * g y ^ 2 =
      (1 - θ) * ∑ y, (∑ x, p x y) * g y ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1]
  ring

/-- The first claim with a general Doeblin constant `θ ≤ 1`. -/
theorem h1_condExp_theta (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (θ : ℝ) (hθ : θ ≤ 1)
    (hdens : ∀ x y, θ * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (g : β → ℝ) (hg : ∑ y, (∑ x, p x y) * g y = 0) :
    ∑ x, (∑ y, p x y * g y) ^ 2 / ∑ y, p x y ≤ (1 - θ) ^ 2 * ∑ y, (∑ x, p x y) * g y ^ 2 := by
  calc ∑ x, (∑ y, p x y * g y) ^ 2 / ∑ y, p x y
      ≤ ∑ x, (1 - θ) * ∑ y, (p x y - θ * ((∑ y', p x y') * ∑ x', p x' y)) * g y ^ 2 :=
        Finset.sum_le_sum fun x _ => h1_row_bound p hp hp1 θ hθ hdens g hg x
    _ = (1 - θ) ^ 2 * ∑ y, (∑ x, p x y) * g y ^ 2 := by
        rw [← Finset.mul_sum, h1_sum_remainder p hp1 θ g]
        ring

theorem lem_3_1_condExp_proof (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (K : ℝ) (hK : 0 ≤ K)
    (hdens : ∀ x y, Real.exp (-K) * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (g : β → ℝ) (hg : ∑ y, (∑ x, p x y) * g y = 0) :
    ∑ x, (∑ y, p x y * g y) ^ 2 / ∑ y, p x y ≤
      (1 - Real.exp (-K)) ^ 2 * ∑ y, (∑ x, p x y) * g y ^ 2 :=
  h1_condExp_theta p hp hp1 (Real.exp (-K)) (Real.exp_le_one_iff.2 (neg_nonpos.2 hK)) hdens g hg

/-- Cauchy–Schwarz over `x` with weights `p_X`:
`(∑_x φ x h x)² ≤ (∑_x p_X x φ x²) (∑_x h x² / p_X x)` when `h x = ∑_y p x y ψ y`. -/
theorem h1_outer_cs (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y) (φ : α → ℝ) (ψ : β → ℝ) :
    (∑ x, φ x * ∑ y, p x y * ψ y) ^ 2 ≤
      (∑ x, (∑ y, p x y) * φ x ^ 2) * ∑ x, (∑ y, p x y * ψ y) ^ 2 / ∑ y, p x y := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => mul_nonneg (Finset.sum_nonneg fun y _ => hp x y) (sq_nonneg _))
    (fun x _ => div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun y _ => hp x y))
    (fun x _ => ?_)
  rcases (Finset.sum_nonneg fun y _ => hp x y : 0 ≤ ∑ y, p x y).eq_or_lt with hPz | hPpos
  · have hrow : ∑ y, p x y * ψ y = 0 :=
      Finset.sum_eq_zero fun y _ => by rw [h1_row_zero p hp x hPz.symm y, zero_mul]
    rw [hrow]
    simp
  · refine le_of_eq ?_
    field_simp

theorem lem_3_1_maxCorr_proof (p : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y)
    (hp1 : ∑ x, ∑ y, p x y = 1) (K : ℝ) (hK : 0 ≤ K)
    (hdens : ∀ x y, Real.exp (-K) * ((∑ y', p x y') * ∑ x', p x' y) ≤ p x y)
    (φ : α → ℝ) (ψ : β → ℝ) (hφ : ∑ x, (∑ y, p x y) * φ x = 0)
    (hψ : ∑ y, (∑ x, p x y) * ψ y = 0) :
    ∑ x, ∑ y, p x y * φ x * ψ y ≤
      (1 - Real.exp (-K)) * Real.sqrt (∑ x, (∑ y, p x y) * φ x ^ 2) *
        Real.sqrt (∑ y, (∑ x, p x y) * ψ y ^ 2) := by
  -- The centring hypothesis `hφ` is not needed for this bound.
  set A : ℝ := ∑ x, (∑ y, p x y) * φ x ^ 2 with hA
  set C : ℝ := ∑ y, (∑ x, p x y) * ψ y ^ 2 with hC
  set L : ℝ := ∑ x, ∑ y, p x y * φ x * ψ y with hL
  have hA0 : 0 ≤ A :=
    Finset.sum_nonneg fun x _ => mul_nonneg (Finset.sum_nonneg fun y _ => hp x y) (sq_nonneg _)
  have hC0 : 0 ≤ C :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Finset.sum_nonneg fun x _ => hp x y) (sq_nonneg _)
  have hθ1 : 0 ≤ 1 - Real.exp (-K) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hK))
  have hLeq : L = ∑ x, φ x * ∑ y, p x y * ψ y := by
    rw [hL]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hL2 : L ^ 2 ≤ A * ((1 - Real.exp (-K)) ^ 2 * C) := by
    rw [hLeq]
    exact (h1_outer_cs p hp φ ψ).trans
      (mul_le_mul_of_nonneg_left (lem_3_1_condExp_proof p hp hp1 K hK hdens ψ hψ) hA0)
  set R : ℝ := (1 - Real.exp (-K)) * Real.sqrt A * Real.sqrt C with hR
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg hθ1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hR2 : R ^ 2 = A * ((1 - Real.exp (-K)) ^ 2 * C) := by
    rw [hR, mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hC0]
    ring
  by_contra hcon
  have hlt : R < L := lt_of_not_ge hcon
  nlinarith [hL2, hR2, hR0, hlt]

end Doeblin

end CriticalGlauber
