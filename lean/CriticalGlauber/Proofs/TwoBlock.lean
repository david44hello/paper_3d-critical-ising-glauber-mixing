-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic
public import CriticalGlauber.Defs.Huang
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The two-block spectral bound

For a probability weight `μ` with full support on the configurations of `Λ` and two blocks
`B₁, B₂`, if the correlation of every centred function of the spins off `B₂` with every centred
function of the spins off `B₁` is at most `κ ≥ 0` times the product of their norms, then
`μ[Var_{B₁}(f)] + μ[Var_{B₂}(f)] ≥ (1 - κ) Var_μ(f)`.

The proof uses the conditional expectation `P_B f(σ) = ∑_τ μ(τ | σ off B) f(τ)`: it depends only
on the spins off `B`, it is an orthogonal projection in `L²(μ)`, and
`μ[Var_B(f)] = ‖f - P_B f‖²`. With `a = P_{B₁} f - μ f` and `b = P_{B₂} f - μ f`, the
Cauchy–Schwarz inequality and the correlation bound give `‖a‖² + ‖b‖² ≤ (1 + κ) Var_μ(f)`.
The covering hypothesis `Λ ⊆ B₁ ∪ B₂` is not used.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

section TwoBlock

variable {Λ : Finset Site}

theorem h2_self_mem_fiber (B : Finset Site) (σ : Config Λ) : σ ∈ fiber B σ := by
  simp [fiber]

theorem h2_mem_fiber_comm {B : Finset Site} {σ τ : Config Λ} :
    τ ∈ fiber B σ ↔ σ ∈ fiber B τ := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩

theorem h2_fiber_eq {B : Finset Site} {σ τ : Config Λ} (h : τ ∈ fiber B σ) :
    fiber B τ = fiber B σ := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
  ext ρ
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hρ x hx
    rw [hρ x hx, h x hx]
  · intro hρ x hx
    rw [hρ x hx, h x hx]

theorem h2_condMeasure_eq (μ : Config Λ → ℝ) {B : Finset Site} {σ τ : Config Λ}
    (h : τ ∈ fiber B σ) : condMeasure μ B τ = condMeasure μ B σ := by
  funext ρ
  simp only [condMeasure, h2_fiber_eq h]

theorem h2_condMeasure_of_not_mem (μ : Config Λ → ℝ) {B : Finset Site} {σ τ : Config Λ}
    (h : τ ∉ fiber B σ) : condMeasure μ B σ τ = 0 := by
  simp [condMeasure, h]

/-- Detailed balance: `μ(σ) μ(τ | σ off B) = μ(τ) μ(σ | τ off B)`. -/
theorem h2_detailed_balance (μ : Config Λ → ℝ) (B : Finset Site) (σ τ : Config Λ) :
    μ σ * condMeasure μ B σ τ = μ τ * condMeasure μ B τ σ := by
  by_cases h : τ ∈ fiber B σ
  · have h' : σ ∈ fiber B τ := h2_mem_fiber_comm.mp h
    simp only [condMeasure, h, h', ↓reduceIte]
    rw [h2_fiber_eq h]
    ring
  · have h' : σ ∉ fiber B τ := fun h' => h (h2_mem_fiber_comm.mp h')
    rw [h2_condMeasure_of_not_mem μ h, h2_condMeasure_of_not_mem μ h']
    ring

theorem h2_sum_condMeasure (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (B : Finset Site)
    (σ : Config Λ) : ∑ τ, condMeasure μ B σ τ = 1 := by
  have hpos : 0 < ∑ ρ ∈ fiber B σ, μ ρ :=
    Finset.sum_pos (fun ρ _ => hμ ρ) ⟨σ, h2_self_mem_fiber B σ⟩
  unfold condMeasure
  rw [Fintype.sum_ite_mem, ← Finset.sum_div, div_self hpos.ne']

/-- The tower property: averaging the conditional mean over `μ` gives the `μ`-mean. -/
theorem h2_tower (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (B : Finset Site)
    (g : Config Λ → ℝ) :
    ∑ σ, μ σ * ∑ τ, condMeasure μ B σ τ * g τ = ∑ σ, μ σ * g σ := by
  calc ∑ σ, μ σ * ∑ τ, condMeasure μ B σ τ * g τ
      = ∑ σ, ∑ τ, μ τ * condMeasure μ B τ σ * g τ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_assoc, h2_detailed_balance]
    _ = ∑ τ, ∑ σ, μ τ * condMeasure μ B τ σ * g τ := Finset.sum_comm
    _ = ∑ τ, μ τ * g τ := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, h2_sum_condMeasure μ hμ B τ, mul_one]

theorem h2_sum_congr_fiber (μ : Config Λ → ℝ) (B : Finset Site) (σ : Config Λ)
    {g g' : Config Λ → ℝ} (h : ∀ τ ∈ fiber B σ, g τ = g' τ) :
    ∑ τ, condMeasure μ B σ τ * g τ = ∑ τ, condMeasure μ B σ τ * g' τ := by
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : τ ∈ fiber B σ
  · rw [h τ hτ]
  · rw [h2_condMeasure_of_not_mem μ hτ, zero_mul, zero_mul]

/-- The conditional expectation `P_B f(σ) = E_μ[f | spins of σ off B]`. -/
noncomputable def h2_proj (μ : Config Λ → ℝ) (B : Finset Site) (f : Config Λ → ℝ)
    (σ : Config Λ) : ℝ :=
  ∑ τ, condMeasure μ B σ τ * f τ

theorem h2_proj_eq_of_mem (μ : Config Λ → ℝ) {B : Finset Site} (f : Config Λ → ℝ)
    {σ τ : Config Λ} (h : τ ∈ fiber B σ) : h2_proj μ B f τ = h2_proj μ B f σ := by
  unfold h2_proj
  rw [h2_condMeasure_eq μ h]

theorem h2_mem_fiber_of_agree {B : Finset Site} {σ τ : Config Λ}
    (h : ∀ x : Λ, (x : Site) ∈ Λ \ B → σ x = τ x) : τ ∈ fiber B σ := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
  intro x hx
  exact (h x (Finset.mem_sdiff.mpr ⟨x.2, hx⟩)).symm

theorem h2_agree_of_mem_fiber {B : Finset Site} {σ τ : Config Λ} (h : τ ∈ fiber B σ) :
    ∀ x : Λ, (x : Site) ∈ Λ \ B → τ x = σ x := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h
  intro x hx
  exact h x (Finset.mem_sdiff.mp hx).2

theorem h2_proj_dependsOn (μ : Config Λ → ℝ) (B : Finset Site) (f : Config Λ → ℝ) :
    DependsOn (Λ \ B) (h2_proj μ B f) := by
  intro σ τ h
  exact (h2_proj_eq_of_mem μ f (h2_mem_fiber_of_agree h)).symm

/-- The law of total variance on the fibers of `B`: `μ[Var_B(f)] = ‖f - P_B f‖²`. -/
theorem h2_expect_condVar (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (B : Finset Site)
    (f : Config Λ → ℝ) :
    expect μ (condVar μ B f) = ∑ σ, μ σ * (f σ - h2_proj μ B f σ) ^ 2 := by
  have key : ∀ σ, condVar μ B f σ =
      ∑ τ, condMeasure μ B σ τ * (f τ - h2_proj μ B f τ) ^ 2 := by
    intro σ
    unfold condVar variance expect
    refine h2_sum_congr_fiber μ B σ fun τ hτ => ?_
    rw [h2_proj_eq_of_mem μ f hτ]
    rfl
  unfold expect
  simp_rw [key]
  exact h2_tower μ hμ B _

/-- The residual `f - P_B f` is orthogonal to every function of the spins off `B`. -/
theorem h2_orth (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (B : Finset Site)
    (f a : Config Λ → ℝ) (ha : DependsOn (Λ \ B) a) :
    ∑ σ, μ σ * ((f σ - h2_proj μ B f σ) * a σ) = 0 := by
  have key : ∀ σ, h2_proj μ B f σ * a σ = ∑ τ, condMeasure μ B σ τ * (f τ * a τ) := by
    intro σ
    unfold h2_proj
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact h2_sum_congr_fiber μ B σ fun τ hτ => by rw [ha τ σ (h2_agree_of_mem_fiber hτ)]
  have hsplit : ∀ σ, μ σ * ((f σ - h2_proj μ B f σ) * a σ) =
      μ σ * (f σ * a σ) - μ σ * (h2_proj μ B f σ * a σ) := fun σ => by ring
  simp_rw [hsplit, Finset.sum_sub_distrib, key, h2_tower μ hμ B, sub_self]

/-- Everything the main argument needs about one block `B`, for the centred conditional
expectation `a = P_B f - μ f`. -/
theorem h2_block (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (B : Finset Site) (f : Config Λ → ℝ) :
    ∃ a : Config Λ → ℝ, DependsOn (Λ \ B) a ∧ expect μ a = 0 ∧
      expect μ (condVar μ B f) = variance μ f - expect μ (fun σ => a σ ^ 2) ∧
      expect μ (fun σ => (f σ - expect μ f) * a σ) = expect μ (fun σ => a σ ^ 2) := by
  set c := expect μ f with hc
  have hdep : DependsOn (Λ \ B) fun σ => h2_proj μ B f σ - c := by
    intro σ τ h
    simp only [h2_proj_dependsOn μ B f σ τ h]
  have horth := h2_orth μ hμ B f (fun σ => h2_proj μ B f σ - c) hdep
  refine ⟨fun σ => h2_proj μ B f σ - c, hdep, ?_, ?_, ?_⟩
  · show ∑ σ, μ σ * (h2_proj μ B f σ - c) = 0
    have hmean : ∑ σ, μ σ * h2_proj μ B f σ = c := h2_tower μ hμ B f
    simp_rw [mul_sub, Finset.sum_sub_distrib, hmean, ← Finset.sum_mul, hμ1, one_mul, sub_self]
  · show expect μ (condVar μ B f) =
      ∑ σ, μ σ * (f σ - c) ^ 2 - ∑ σ, μ σ * (h2_proj μ B f σ - c) ^ 2
    rw [h2_expect_condVar μ hμ B f, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    have e : ∀ σ, μ σ * (f σ - h2_proj μ B f σ) ^ 2 + μ σ * (h2_proj μ B f σ - c) ^ 2 =
        μ σ * (f σ - c) ^ 2 -
          2 * (μ σ * ((f σ - h2_proj μ B f σ) * (h2_proj μ B f σ - c))) :=
      fun σ => by ring
    simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, horth, mul_zero, sub_zero]
  · show ∑ σ, μ σ * ((f σ - c) * (h2_proj μ B f σ - c)) =
      ∑ σ, μ σ * (h2_proj μ B f σ - c) ^ 2
    have e : ∀ σ, μ σ * ((f σ - c) * (h2_proj μ B f σ - c)) =
        μ σ * (h2_proj μ B f σ - c) ^ 2 +
          μ σ * ((f σ - h2_proj μ B f σ) * (h2_proj μ B f σ - c)) := fun σ => by ring
    simp_rw [e, Finset.sum_add_distrib, horth, add_zero]

/-- Weighted Cauchy–Schwarz inequality. -/
theorem h2_cauchy_schwarz {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (u v : Ω → ℝ) :
    (expect μ fun ω => u ω * v ω) ^ 2 ≤
      (expect μ fun ω => u ω ^ 2) * expect μ fun ω => v ω ^ 2 := by
  unfold expect
  have e1 : (∑ ω, μ ω * (u ω * v ω)) = ∑ ω, (√(μ ω) * u ω) * (√(μ ω) * v ω) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hμ ω)]
  have e2 : ∀ w : Ω → ℝ, (∑ ω, μ ω * w ω ^ 2) = ∑ ω, (√(μ ω) * w ω) ^ 2 := by
    intro w
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (hμ ω)]
  rw [e1, e2 u, e2 v]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem h2_expect_sq_nonneg {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (u : Ω → ℝ) : 0 ≤ expect μ fun ω => u ω ^ 2 :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (sq_nonneg _)

/-- The real-number core of the argument: from `S² ≤ V (S + 2 ⟨a, b⟩)` with
`⟨a, b⟩ ≤ κ ‖a‖ ‖b‖` and `S = ‖a‖² + ‖b‖²`, deduce `(1 - κ) V ≤ (V - ‖a‖²) + (V - ‖b‖²)`. -/
theorem h2_real_core (V A B AB κ : ℝ) (hV : 0 ≤ V) (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ0 : 0 ≤ κ)
    (hAB : AB ≤ κ * √B * √A) (hCS : (A + B) ^ 2 ≤ V * (A + B + 2 * AB)) :
    (1 - κ) * V ≤ (V - A) + (V - B) := by
  have hx : √A ^ 2 = A := Real.sq_sqrt hA
  have hy : √B ^ 2 = B := Real.sq_sqrt hB
  have hN : A + B + 2 * AB ≤ (1 + κ) * (A + B) := by
    nlinarith [mul_nonneg hκ0 (sq_nonneg (√A - √B))]
  have hS : (A + B) * (A + B) ≤ (A + B) * ((1 + κ) * V) := by
    calc (A + B) * (A + B) = (A + B) ^ 2 := by ring
      _ ≤ V * (A + B + 2 * AB) := hCS
      _ ≤ V * ((1 + κ) * (A + B)) := mul_le_mul_of_nonneg_left hN hV
      _ = (A + B) * ((1 + κ) * V) := by ring
  rcases (add_nonneg hA hB).eq_or_lt with h0 | hpos
  · nlinarith
  · have := le_of_mul_le_mul_left hS hpos
    nlinarith

theorem lem_3_2_proof {Λ : Finset Site} (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ)
    (hμ1 : ∑ σ, μ σ = 1) (B₁ B₂ : Finset Site) (hcover : Λ ⊆ B₁ ∪ B₂) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ a b : Config Λ → ℝ, DependsOn (Λ \ B₂) a → DependsOn (Λ \ B₁) b →
      expect μ a = 0 → expect μ b = 0 →
      expect μ (fun σ => a σ * b σ) ≤
        κ * Real.sqrt (expect μ fun σ => a σ ^ 2) * Real.sqrt (expect μ fun σ => b σ ^ 2))
    (f : Config Λ → ℝ) :
    (1 - κ) * variance μ f ≤ expect μ (condVar μ B₁ f) + expect μ (condVar μ B₂ f) := by
  -- The covering hypothesis `hcover` is not needed for this inequality.
  have hμ' : ∀ σ, 0 ≤ μ σ := fun σ => (hμ σ).le
  obtain ⟨a, ha, ha0, haV, haG⟩ := h2_block μ hμ hμ1 B₁ f
  obtain ⟨b, hb, hb0, hbV, hbG⟩ := h2_block μ hμ hμ1 B₂ f
  have hab := hκ b a hb ha hb0 ha0
  have hCS := h2_cauchy_schwarz μ hμ' (fun σ => f σ - expect μ f) (fun σ => a σ + b σ)
  have hG : (expect μ fun σ => (f σ - expect μ f) * (a σ + b σ)) =
      (expect μ fun σ => a σ ^ 2) + expect μ fun σ => b σ ^ 2 := by
    rw [← haG, ← hbG]
    unfold expect
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hN : (expect μ fun σ => (a σ + b σ) ^ 2) =
      (expect μ fun σ => a σ ^ 2) + (expect μ fun σ => b σ ^ 2) +
        2 * expect μ (fun σ => b σ * a σ) := by
    unfold expect
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hG, hN] at hCS
  rw [haV, hbV]
  exact h2_real_core (variance μ f) _ _ _ κ (h2_expect_sq_nonneg μ hμ' _)
    (h2_expect_sq_nonneg μ hμ' _) (h2_expect_sq_nonneg μ hμ' _) hκ0 hab hCS

end TwoBlock

end CriticalGlauber
