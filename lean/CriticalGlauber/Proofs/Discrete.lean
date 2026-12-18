-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Entropy
public import CriticalGlauber.Defs.Dynamics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! # Contraction of a uniform-site update -/

variable {μ : Config Λ → ℝ} {f : Config Λ → ℝ}

theorem card_real_pos (hne : Λ.Nonempty) : 0 < (Λ.card : ℝ) := by
  exact_mod_cast card_pos.mpr hne

theorem step_mean (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) (f : Config Λ → ℝ) :
    expect μ (heatBathStep μ f) = expect μ f := by
  simp only [heatBathStep, expect, ← mul_div_assoc, ← Finset.sum_div, mul_sum (s := Λ)]
  rw [sum_comm]
  simp_rw [h2_tower μ hμ _ f]
  rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_real_pos hne).ne']

theorem iterate_mean (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) (f : Config Λ → ℝ) (k : ℕ) :
    expect μ ((heatBathStep μ)^[k] f) = expect μ f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', step_mean hμ hne, ih]

theorem unit_mean {ν : Config Λ → ℝ} (hν : ∀ σ, 0 ≤ ν σ) (h1 : ∑ σ, ν σ = 1)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) : 0 ≤ expect ν f ∧ expect ν f ≤ 1 := by
  refine ⟨mean_nonneg hν (fun σ => (hf σ).1), ?_⟩
  exact le_trans (sum_le_sum fun σ _ => mul_le_of_le_one_right (hν σ) (hf σ).2) h1.le

theorem iterate_unit (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (k : ℕ) (σ : Config Λ) :
    0 ≤ (heatBathStep μ)^[k] f σ ∧ (heatBathStep μ)^[k] f σ ≤ 1 := by
  induction k generalizing σ with
  | zero => exact hf σ
  | succ k ih =>
    have hc (x : Site) := unit_mean (cond_nonneg hμ {x} σ) (h2_sum_condMeasure μ hμ {x} σ) ih
    rw [Function.iterate_succ_apply', heatBathStep]
    refine ⟨div_nonneg (sum_nonneg fun x _ => (hc x).1) (card_real_pos hne).le, ?_⟩
    apply (div_le_iff₀ (card_real_pos hne)).mpr
    exact le_trans (sum_le_sum (fun x _ => (hc x).2)) (by simp)

theorem unit_error (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (k : ℕ) (σ : Config Λ) :
    |(heatBathStep μ)^[k] f σ - expect μ f| ≤ 1 := by
  obtain ⟨hlo,hhi⟩ := unit_mean (fun τ => (hμ τ).le) h1 hf
  obtain ⟨hlo',hhi'⟩ := iterate_unit hμ hne hf k σ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem variance_formula {ν : Config Λ → ℝ} (h1 : ∑ σ, ν σ = 1) (f : Config Λ → ℝ) :
    variance ν f = expect ν (fun τ => f τ ^ 2) - expect ν f ^ 2 := by
  simpa only [covariance, variance, sq] using covariance_formula h1 f f

theorem step_square (hne : Λ.Nonempty) (μ : Config Λ → ℝ) (f : Config Λ → ℝ) (σ : Config Λ) :
    (Λ.card : ℝ) * heatBathStep μ f σ ^ 2 ≤
      ∑ x ∈ Λ, expect (condMeasure μ {x} σ) f ^ 2 := by
  let g := fun x : Site => expect (condMeasure μ {x} σ) f
  have hh := h1_weighted_cs Λ (fun _ => 1) g (fun _ _ => zero_le_one)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hh
  unfold heatBathStep
  have hn := card_real_pos hne
  rw [div_pow, sq (Λ.card : ℝ), ← mul_div_assoc, mul_div_mul_left _ _ hn.ne']
  exact (div_le_iff₀' hn).mpr hh

theorem variance_step (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty)
    (f : Config Λ → ℝ) :
    (Λ.card : ℝ) * variance μ (heatBathStep μ f) ≤
      (Λ.card : ℝ) * variance μ f - dirichletForm μ f := by
  have hsite (x : Site) : expect μ (fun σ => expect (condMeasure μ {x} σ) f ^ 2) =
      expect μ (fun τ => f τ ^ 2) - expect μ (condVar μ {x} f) := by
    have he (σ : Config Λ) : condVar μ {x} f σ =
        expect (condMeasure μ {x} σ) (fun τ => f τ ^ 2) - expect (condMeasure μ {x} σ) f ^ 2 :=
      variance_formula (h2_sum_condMeasure μ hμ {x} σ) _
    have he' : expect μ (condVar μ {x} f) =
        expect μ (fun τ => f τ ^ 2) - expect μ (fun σ => expect (condMeasure μ {x} σ) f ^ 2) := by
      unfold expect
      simp_rw [he, expect, mul_sub, sum_sub_distrib]
      rw [h2_tower μ hμ {x} (fun τ => f τ ^ 2)]
    rw [he', sub_sub_cancel]
  have hh := expect_mono hμ (step_square hne μ f)
  have he : (Λ.card : ℝ) * expect μ (fun σ => heatBathStep μ f σ ^ 2) ≤
      ∑ x ∈ Λ, expect μ (fun σ => expect (condMeasure μ {x} σ) f ^ 2) := by
    unfold expect at *
    rw [mul_sum, sum_comm (s := Λ)]
    simpa only [mul_sum, mul_left_comm (Λ.card : ℝ)] using hh
  simp_rw [hsite, sum_sub_distrib, sum_const, nsmul_eq_mul] at he
  rw [variance_formula h1, variance_formula h1, step_mean hμ hne, dirichletForm]
  linarith

theorem variance_decay (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty)
    {A : ℝ} (hA : 0 < A) (hp : ∀ g, variance μ g ≤ A * dirichletForm μ g)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (k : ℕ) :
    variance μ ((heatBathStep μ)^[k] f) ≤ Real.exp (-(k : ℝ) / (Λ.card * A)) := by
  have hn := card_real_pos hne
  have step (g : Config Λ → ℝ) : variance μ (heatBathStep μ g) ≤
      Real.exp (-1 / (Λ.card * A)) * variance μ g := by
    have hv : 0 ≤ variance μ g := h2_expect_sq_nonneg μ (fun σ => (hμ σ).le) _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hv)
    field_simp
    have hstep := mul_le_mul_of_nonneg_right (variance_step hμ h1 hne g) hA.le
    linarith [hp g]
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.cast_zero, neg_zero, zero_div, Real.exp_zero]
    refine le_trans (b := ∑ σ, μ σ) ?_ h1.le
    refine sum_le_sum fun σ _ => mul_le_of_le_one_right (hμ σ).le ?_
    have hh := unit_error hμ h1 hne hf 0 σ
    simpa using (sq_le_sq.mpr (show |f σ - expect μ f| ≤ |(1 : ℝ)| by simpa using hh))
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, neg_add, add_div, Real.exp_add, mul_comm]
    exact (step _).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

end

end CriticalGlauber
