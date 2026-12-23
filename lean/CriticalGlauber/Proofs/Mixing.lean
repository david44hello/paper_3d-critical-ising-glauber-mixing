-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Poisson
public import CriticalGlauber.Proofs.Volume
public import CriticalGlauber.Proofs.WarmStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! # Worst-start mixing with arbitrary fields

Huang's estimate is used twice, for the Poincaré bound and the singleton
estimate. The upper bound for the mixing time is uniform in all external fields. -/

theorem thm_1_1_3_proof (βc : ℝ) (hHuang : HuangDecoupling βc) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
      ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
        ∀ t : ℝ, (L : ℝ) ^ C ≤ t → ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) →
          ∀ σ : Config Λ,
            |heatBathSemigroup (isingMeasure Λ J h η) t f σ - expect (isingMeasure Λ J h η) f| ≤
              1 / 4 := by
  obtain ⟨K,hK,hd⟩ := reveal_bound hHuang
  obtain ⟨c,hc⟩ := thm_1_1_1_poincare_proof βc hHuang
  obtain ⟨C,hC⟩ := h8_scale_proof K c hK
  refine ⟨C, ?_⟩
  intro L hL a Λ hΛ hne J h η hJ t ht f hf σ
  let μ := isingMeasure Λ J h η
  have hμ : ∀ τ, 0 < μ τ := fun τ => h4_isingMeasure_pos J h η τ
  have h1 : ∑ τ, μ τ = 1 := h4_isingMeasure_sum Λ J h η
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hz := mul_nonneg (card_real_pos hne).le ((Real.rpow_pos_of_pos hL' C).le.trans ht)
  exact h7_poisson_bound _ _ (expect μ f) hz (hC L hL a Λ hΛ hne t ht)
    (fun k => (heatBathStep μ)^[k] f σ) (fun k => unit_error hμ h1 hne hf k σ)
    (fun k hk => discrete_mixing hμ h1 hne (hd Λ J h η hJ) hK
      (Real.rpow_pos_of_pos hL' c) (hc L hL a Λ hΛ J h η hJ) hf k hk σ)

end

end CriticalGlauber
