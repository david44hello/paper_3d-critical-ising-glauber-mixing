-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.EntropyLoss
public import CriticalGlauber.Proofs.ProductTilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-- Conditional entropy of a function, at a fixed exterior. -/
def localEnt (μ : Config Λ → ℝ) (A : Finset Site) (f : Config Λ → ℝ) (σ : Config Λ) : ℝ :=
  entropy (condMeasure μ A σ) f

theorem cond_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (A : Finset Site) (σ τ : Config Λ) : 0 ≤ condMeasure μ A σ τ := by
  unfold condMeasure
  split
  · exact (div_pos (hμ τ) (fiber_mass_pos hμ A σ)).le
  · exact le_rfl

theorem cond_pos_diag {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (A : Finset Site) (σ : Config Λ) : 0 < condMeasure μ A σ σ := by
  rw [condMeasure, ite_eq_left (h2_self_mem_fiber _ _)]
  exact div_pos (hμ σ) (fiber_mass_pos hμ A σ)

theorem localEnt_loss {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (A : Finset Site)
    (f : Config Λ → ℝ) :
    expect μ (localEnt μ A f) = expect μ (fun σ => loss (f σ) (h2_proj μ A f σ)) := by
  rw [← expect_cond hμ A (fun σ => loss (f σ) (h2_proj μ A f σ))]
  refine congrArg (expect μ) (funext fun σ => ?_)
  rw [localEnt, entropy_eq_loss (h2_sum_condMeasure μ hμ A σ)]
  refine h2_sum_congr_fiber μ A σ fun τ hτ => ?_
  rw [h2_proj_eq_of_mem μ f hτ]
  rfl

theorem loss_local_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (A : Finset Site)
    {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ) (σ : Config Λ) :
    0 ≤ loss (f σ) (h2_proj μ A f σ) :=
  loss_nonneg (hf σ) (mean_nonneg (cond_nonneg hμ A σ) hf)
    (mean_pos_at (cond_nonneg hμ A σ) hf σ (cond_pos_diag hμ A σ))

theorem tilt_cross_zero {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (A B : Finset Site) (hs : Disjoint (Λ \ B) (Λ \ A)) (f : Config Λ → ℝ) :
    expect (productTilt μ (sdiff_subset (t := B)) (sdiff_subset (t := A)))
      (fun σ => (h2_proj μ B f σ - expect μ f) * (h2_proj μ A f σ - expect μ f) /
        expect μ f) = 0 := by
  have hd (S : Finset Site) : DependsOn (Λ \ S) (fun σ => h2_proj μ S f σ - expect μ f) := by
    intro σ τ he
    exact congrArg (fun x => x - expect μ f) (h2_proj_dependsOn μ S f σ τ he)
  have hz : expect μ (fun σ => h2_proj μ B f σ - expect μ f) = 0 := by
    unfold expect h2_proj
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hμ1, one_mul, h2_tower μ hμ B f, sub_self]
  have he := productTilt_indep hμ sdiff_subset sdiff_subset hs (hd B) (hd A)
  rw [hz, zero_mul] at he
  unfold expect at he ⊢
  simp only [← mul_div_assoc, ← Finset.sum_div, he, zero_div]

theorem tilt_entropy_bound {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (A B : Finset Site) (hs : Disjoint (Λ \ B) (Λ \ A)) {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ)
    (ν : Config Λ → ℝ) (hν : ∀ σ, 0 < ν σ)
    (he : ν = productTilt μ (sdiff_subset (t := B)) (sdiff_subset (t := A))) :
    expect ν (fun σ => loss (f σ) (expect μ f)) ≤
      expect ν (fun σ => loss (f σ) (h2_proj μ B f σ) + loss (f σ) (h2_proj μ A f σ)) := by
  have hz := tilt_cross_zero hμ hμ1 A B hs f
  rw [← he] at hz
  rw [← add_zero (expect ν (fun σ => loss (f σ) (h2_proj μ B f σ) +
    loss (f σ) (h2_proj μ A f σ))), ← hz]
  unfold expect
  rw [← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hν σ).le
  exact loss_split (hf σ) (mean_nonneg (cond_nonneg hμ B σ) hf)
    (mean_nonneg (cond_nonneg hμ A σ) hf) (mean_nonneg (fun τ => (hμ τ).le) hf)
    (mean_pos_at (cond_nonneg hμ B σ) hf σ (cond_pos_diag hμ B σ))
    (mean_pos_at (cond_nonneg hμ A σ) hf σ (cond_pos_diag hμ A σ))
    (mean_pos_at (fun τ => (hμ τ).le) hf σ (hμ σ))

/-- Two-block entropy comparison with loss `exp(2K)`, proved by product reweighting. -/
theorem entropy_split {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (A B : Finset Site) (hcov : Λ ⊆ A ∪ B) {K : ℝ}
    (hd : ∀ b e, 0 < jointProb μ (Λ \ B) (Λ \ A) b e →
      |Real.log (jointProb μ (Λ \ B) (Λ \ A) b e /
        (marginalProb μ (Λ \ B) b * marginalProb μ (Λ \ A) e))| ≤ K)
    {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    Real.exp (-(2*K)) * entropy μ f ≤ expect μ (localEnt μ A f) + expect μ (localEnt μ B f) := by
  have hs : Disjoint (Λ \ B) (Λ \ A) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hxΛ, hxB⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hcov hxΛ)).elim (mem_sdiff.mp hy).2 hxB
  let ν := productTilt μ (sdiff_subset (t := B)) (sdiff_subset (t := A))
  have hb := productTilt_bounds hμ sdiff_subset sdiff_subset hs hd
  have hν : ∀ σ, 0 < ν σ := fun σ => lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hμ σ)) (hb σ).1
  apply le_of_mul_le_mul_left _ (Real.exp_pos K)
  rw [← mul_assoc, ← Real.exp_add, show K + -(2*K) = -K by ring, entropy_eq_loss hμ1,
    localEnt_loss hμ, localEnt_loss hμ, add_comm (expect μ _)]
  calc
    _ ≤ expect ν (fun σ => loss (f σ) (expect μ f)) := by
      rw [expect, mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb σ).1
        (loss_nonneg (hf σ) (mean_nonneg (fun τ => (hμ τ).le) hf)
          (mean_pos_at (fun τ => (hμ τ).le) hf σ (hμ σ)))
    _ ≤ _ := (tilt_entropy_bound hμ hμ1 A B hs hf ν hν rfl).trans (by
      unfold expect
      rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun σ _ => ?_
      rw [← mul_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb σ).2
        (add_nonneg (loss_local_nonneg hμ B hf σ) (loss_local_nonneg hμ A hf σ)))

end

end CriticalGlauber
