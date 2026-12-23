-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Conditional

/-!
# Decoupling from the energy

For a law `μ = exp E / Z` the conditional law of the spins in `U` changes at most by the factor `exp K` when the spins outside change, if the
mixed second difference of `E` in the spins of `U` and in the outer spins is at most `K`.  If `E` is a sum of terms, only the terms count that
contain spins of `U` and outer spins that may change.  This gives the Markov property (`K = 0`) and the cost of a single site.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

theorem condMass_self (μ : Config Λ → ℝ) (U : Finset Site) (τ σ : Config Λ) :
    condMass μ U τ U σ = condLaw μ U τ (h4_restrict U σ) := by
  rw [condMass, sum_eq_single_of_mem (h4_glue U τ (h4_restrict U σ)) ?_ ?_]
  · rfl
  · refine mem_agree.mpr fun x hx => ?_
    simp [h4_glue, h4_restrict, hx, x.property]
  · intro ρ hρ hne
    by_cases hf : ρ ∈ fiber U τ
    · refine absurd ?_ hne
      rw [← h4_glue_restrict U τ ρ hf]
      congr 1
      funext x
      exact mem_agree.mp hρ ⟨x, (mem_inter.mp x.property).1⟩ (mem_inter.mp x.property).2
    · exact h4_condMeasure_zero μ U τ ρ hf

theorem fiber_sum_glue (μ : Config Λ → ℝ) (U : Finset Site) (τ : Config Λ) :
    ∑ σ ∈ fiber U τ, μ σ = ∑ ρ : Config (Λ ∩ U), μ (h4_glue U τ ρ) := by
  rw [h4_sum_sub U τ (fiber U τ) subset_rfl]
  simp only [h4_glue_mem_fiber, ite_true]

/-- Decoupling from a bound for the mixed second difference of the energy. -/
theorem dec_of_energy {E : Config Λ → ℝ} {Z : ℝ} (hZ : 0 < Z) (hE : ∀ σ, μ σ = Real.exp (E σ) / Z) {O U W : Finset Site} {K : ℝ}
    (hOU : Disjoint O U) (hUW : Disjoint U W)
    (h : ∀ τ τ' : Config Λ, τ' ∈ agree O τ → ∀ ρ ρ' : Config (Λ ∩ U),
      E (h4_glue U τ ρ) + E (h4_glue U τ' ρ') - E (h4_glue U τ' ρ) - E (h4_glue U τ ρ') ≤ K) : Dec μ O U W K := by
  have hμ : ∀ σ, 0 < μ σ := fun σ => by rw [hE]; exact div_pos (Real.exp_pos _) hZ
  refine dec_of_average hμ (I := U) hOU hUW.symm fun σ τ τ' hτ hτ' => ?_
  rw [condMass_self, condMass_self, condLaw_eq, condLaw_eq, fiber_sum_glue, fiber_sum_glue]
  set ρ := h4_restrict U σ
  have hs : ∀ τ : Config Λ, 0 < ∑ ρ : Config (Λ ∩ U), μ (h4_glue U τ ρ) := fun τ => sum_pos (fun _ _ => hμ _) univ_nonempty
  rw [div_le_iff₀ (hs τ), mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (hs τ'), mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun ρ' _ => ?_
  have hag : τ' ∈ agree O τ := by rw [agree_congr hτ]; exact hτ'
  have h4 := h τ τ' hag ρ ρ'
  rw [hE, hE, hE, hE]
  have e1 : Real.exp (E (h4_glue U τ ρ)) / Z * (Real.exp (E (h4_glue U τ' ρ')) / Z) =
      Real.exp (E (h4_glue U τ ρ) + E (h4_glue U τ' ρ')) / Z ^ 2 := by rw [Real.exp_add]; ring
  have e2 : Real.exp K * (Real.exp (E (h4_glue U τ' ρ)) / Z * (Real.exp (E (h4_glue U τ ρ')) / Z)) =
      Real.exp (K + (E (h4_glue U τ' ρ) + E (h4_glue U τ ρ'))) / Z ^ 2 := by rw [Real.exp_add, Real.exp_add]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)

/-- The mixed second difference of a sum of terms. -/
theorem second_difference_le {ι : Type*} [DecidableEq ι] {B B₀ : Finset ι} (hB₀ : B₀ ⊆ B) (T : ι → Config Λ → ℝ) (D : ι → Finset Site)
    (hD : ∀ b ∈ B, DependsOn (D b) (T b)) {β : ℝ} (hT : ∀ b ∈ B₀, ∀ σ, |T b σ| ≤ β) {O U : Finset Site}
    (hrest : ∀ b ∈ B, b ∉ B₀ → Disjoint (D b) U ∨ D b ⊆ U ∪ O) {τ τ' : Config Λ} (hτ : τ' ∈ agree O τ) (ρ ρ' : Config (Λ ∩ U)) :
    ∑ b ∈ B, T b (h4_glue U τ ρ) + ∑ b ∈ B, T b (h4_glue U τ' ρ') - ∑ b ∈ B, T b (h4_glue U τ' ρ) - ∑ b ∈ B, T b (h4_glue U τ ρ') ≤
      B₀.card * (4 * β) := by
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sdiff hB₀, sum_eq_zero fun b hb => ?_, zero_add,
    ← nsmul_eq_mul]
  · refine sum_le_card_nsmul _ _ _ fun b hb => ?_
    have h1 := abs_le.mp (hT b hb (h4_glue U τ ρ))
    have h2 := abs_le.mp (hT b hb (h4_glue U τ' ρ'))
    have h3 := abs_le.mp (hT b hb (h4_glue U τ' ρ))
    have h4 := abs_le.mp (hT b hb (h4_glue U τ ρ'))
    linarith
  · obtain ⟨hbB, hb₀⟩ := mem_sdiff.mp hb
    have hout : ∀ (τ : Config Λ) (ρ : Config (Λ ∩ U)) (x : Λ), (x : Site) ∉ U → h4_glue U τ ρ x = τ x := fun τ ρ x hx => by
      simp [h4_glue, hx]
    have hin : ∀ (τ τ' : Config Λ) (ρ : Config (Λ ∩ U)) (x : Λ), (x : Site) ∈ U → h4_glue U τ ρ x = h4_glue U τ' ρ x :=
      fun τ τ' ρ x hx => by simp [h4_glue, hx]
    rcases hrest b hbB hb₀ with h | h
    · have e : ∀ (τ : Config Λ) (ρ ρ' : Config (Λ ∩ U)), T b (h4_glue U τ ρ) = T b (h4_glue U τ ρ') := fun τ ρ ρ' =>
        hD b hbB _ _ fun x hx => by rw [hout τ ρ x (disjoint_left.mp h hx), hout τ ρ' x (disjoint_left.mp h hx)]
      rw [e τ ρ ρ', e τ' ρ ρ']
      ring
    · have e : ∀ ρ : Config (Λ ∩ U), T b (h4_glue U τ ρ) = T b (h4_glue U τ' ρ) := fun ρ =>
        hD b hbB _ _ fun x hx => by
          by_cases hxU : (x : Site) ∈ U
          · exact hin τ τ' ρ x hxU
          · rw [hout τ ρ x hxU, hout τ' ρ x hxU]
            exact (mem_agree.mp hτ x ((mem_union.mp (h hx)).resolve_left hxU)).symm
      rw [e ρ, e ρ']
      ring

end

end CriticalGlauber
