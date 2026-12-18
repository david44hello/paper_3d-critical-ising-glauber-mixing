-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Poincare
public import CriticalGlauber.Defs.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! A pointwise entropy comparison. The extra product term in `loss_split`
has zero integral after the two observed blocks are made independent.
The zero case uses only the convention `0 log 0 = 0`. -/

def loss (x a : ℝ) : ℝ := x * Real.log x - x * Real.log a - x + a

theorem loss_nonneg {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hs : 0 < x → 0 < a) :
    0 ≤ loss x a := by
  rcases hx.eq_or_lt with hx | hx
  · simpa [loss, ← hx]
  have ha' := hs hx
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos ha' hx)) hx.le
  rw [Real.log_div ha'.ne' hx.ne', sub_mul _ 1, div_mul_cancel₀ _ hx.ne'] at hl
  unfold loss
  linarith

theorem loss_split {x a b m : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hxa : 0 < x → 0 < a) (hxb : 0 < x → 0 < b) (hxm : 0 < x → 0 < m) :
    loss x m ≤ loss x a + loss x b + (a - m) * (b - m) / m := by
  rcases hm.eq_or_lt with hm | hm
  · have hx0 := hx.antisymm (le_of_not_gt fun he => (hxm he).ne hm)
    simp [← hm, ← hx0, loss, add_nonneg ha hb]
  have hc : 0 < x → 0 < a * b / m := fun ht => div_pos (mul_pos (hxa ht) (hxb ht)) hm
  have hn := loss_nonneg hx (div_nonneg (mul_nonneg ha hb) hm.le) hc
  suffices loss x a + loss x b + (a - m) * (b - m) / m =
      loss x m + loss x (a * b / m) from this.symm ▸ le_add_of_nonneg_right hn
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx]
    simp only [loss, zero_mul]
    field_simp
    ring
  · unfold loss
    rw [Real.log_div (mul_pos (hxa hx) (hxb hx)).ne' hm.ne',
      Real.log_mul (hxa hx).ne' (hxb hx).ne']
    field_simp
    ring

section Means

variable {Ω : Type*} [Fintype Ω] {ν : Ω → ℝ} {f : Ω → ℝ}

theorem entropy_eq_loss (h1 : ∑ σ, ν σ = 1) (g : Ω → ℝ) :
    entropy ν g = expect ν (fun σ => loss (g σ) (expect ν g)) := by
  unfold entropy
  generalize hm : expect ν g = m
  unfold expect loss
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have he : ∑ σ, ν σ * g σ = m := hm
  simp_rw [← mul_assoc, ← sum_mul, h1, he]
  ring

theorem mean_nonneg (hν : ∀ σ, 0 ≤ ν σ) (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ expect ν f :=
  sum_nonneg fun σ _ => mul_nonneg (hν σ) (hf σ)

theorem mean_pos_at (hν : ∀ σ, 0 ≤ ν σ) (hf : ∀ σ, 0 ≤ f σ) (τ : Ω)
    (ht : 0 < ν τ) (hft : 0 < f τ) : 0 < expect ν f :=
  lt_of_lt_of_le (mul_pos ht hft) (single_le_sum (f := fun σ => ν σ * f σ)
    (fun σ _ => mul_nonneg (hν σ) (hf σ)) (mem_univ τ))

theorem entropy_nonneg (hν : ∀ σ, 0 ≤ ν σ) (h1 : ∑ σ, ν σ = 1) (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ entropy ν f := by
  rw [entropy_eq_loss h1]
  apply sum_nonneg
  intro σ _
  rcases (hν σ).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
  exact mul_nonneg hp.le (loss_nonneg (hf σ) (mean_nonneg hν hf) (mean_pos_at hν hf σ hp))

theorem covariance_formula (h1 : ∑ σ, ν σ = 1) (f g : Ω → ℝ) :
    covariance ν f g = expect ν (fun σ => f σ * g σ) - expect ν f * expect ν g := by
  unfold covariance
  generalize hf : expect ν f = a
  generalize hg : expect ν g = b
  have he (σ : Ω) : ν σ * ((f σ - a) * (g σ - b)) =
      ν σ * (f σ * g σ) - ν σ * f σ * b - ν σ * g σ * a + ν σ * (a * b) := by ring
  unfold expect at *
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, hf, hg]
  ring

theorem entropy_le_cov (hν : ∀ σ, 0 ≤ ν σ) (h1 : ∑ σ, ν σ = 1) (hf : ∀ σ, 0 < f σ) :
    entropy ν f ≤ covariance ν f (fun σ => Real.log (f σ)) := by
  rw [covariance_formula h1, entropy]
  apply sub_le_sub_left
  have hm : 0 < expect ν f := by
    by_contra! hn
    have hz : ∀ σ, ν σ = 0 := fun σ => le_antisymm (le_of_not_gt fun ht =>
      (mean_pos_at hν (fun ρ => (hf ρ).le) σ ht (hf σ)).not_ge hn) (hν σ)
    simp [hz] at h1
  have hs : 0 ≤ ∑ σ, ν σ * loss (expect ν f) (f σ) :=
    sum_nonneg fun σ _ => mul_nonneg (hν σ)
      (loss_nonneg hm.le (hf σ).le (fun _ => hf σ))
  let m := expect ν f
  have he (σ : Ω) : ν σ * loss m (f σ) =
      ν σ * (m * Real.log m - m) - m * (ν σ * Real.log (f σ)) + ν σ * f σ := by
    unfold loss
    ring
  change 0 ≤ ∑ σ, ν σ * loss m (f σ) at hs
  simp only [he, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, one_mul] at hs
  unfold m expect at *
  linarith

end Means

end

end CriticalGlauber
