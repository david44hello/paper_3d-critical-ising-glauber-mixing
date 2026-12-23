-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Separated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! Change only the law of the two observed blocks, keeping the conditional
law of every other spin. Under this change the blocks become independent. -/

variable {U V : Finset Site}

def spinMass (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (u : Config U) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ => spinsOn hu σ = u), μ σ

def productTilt (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ) (σ : Config Λ) : ℝ :=
  μ σ * ((spinMass μ hu (spinsOn hu σ) * spinMass μ hv (spinsOn hv σ)) /
    pairLaw μ hu hv (spinsOn hu σ) (spinsOn hv σ))

theorem productTilt_pair {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hs : Disjoint U V) (u : Config U) (v : Config V) :
    pairLaw (productTilt μ hu hv) hu hv u v = spinMass μ hu u * spinMass μ hv v := by
  have hp := pairLaw_pos hμ hu hv hs u v
  calc
    _ = pairLaw μ hu hv u v * ((spinMass μ hu u * spinMass μ hv v) / pairLaw μ hu hv u v) := by
      unfold pairLaw
      rw [sum_mul]
      refine sum_congr rfl fun σ hσ => ?_
      obtain ⟨he,he'⟩ := (mem_filter.mp hσ).2
      unfold productTilt
      rw [he, he']
      rfl
    _ = _ := mul_div_cancel₀ _ hp.ne'

theorem productTilt_indep {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hs : Disjoint U V) {a b : Config Λ → ℝ} (ha : DependsOn U a) (hb : DependsOn V b) :
    expect (productTilt μ hu hv) (fun σ => a σ * b σ) = expect μ a * expect μ b := by
  obtain ⟨φ,hφ⟩ := depends_factor hu ha
  obtain ⟨ψ,hψ⟩ := depends_factor hv hb
  have hφ' : (fun σ => φ (spinsOn hu σ)) = a := funext hφ
  have hψ' : (fun σ => ψ (spinsOn hv σ)) = b := funext hψ
  rw [← hφ', ← hψ', ← expect_pairLaw, ← expect_spinsOn, ← expect_spinsOn μ hv]
  simp_rw [productTilt_pair hμ hu hv hs]
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  unfold spinMass
  exact sum_congr rfl fun _ _ => by ring

theorem productTilt_bounds {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hs : Disjoint U V) {K : ℝ} (hd : ∀ b e, 0 < jointProb μ U V b e →
      |Real.log (jointProb μ U V b e / (marginalProb μ U b * marginalProb μ V e))| ≤ K)
    (σ : Config Λ) :
    Real.exp (-K) * μ σ ≤ productTilt μ hu hv σ ∧
      productTilt μ hu hv σ ≤ Real.exp K * μ σ := by
  let u := spinsOn hu σ
  let v := spinsOn hv σ
  have hpos := pairLaw_pos hμ hu hv hs u v
  have hf : 0 < spinMass μ hu u := by
    rw [spinMass, ← pairLaw_fst μ hu hv]
    exact sum_pos (fun z _ => pairLaw_pos hμ hu hv hs u z) univ_nonempty
  have hg : 0 < spinMass μ hv v := by
    rw [spinMass, ← pairLaw_snd μ hu hv]
    exact sum_pos (fun z _ => pairLaw_pos hμ hu hv hs z v) univ_nonempty
  have hl : |Real.log (pairLaw μ hu hv u v / (spinMass μ hu u * spinMass μ hv v))| ≤ K := by
    simp only [spinMass, spinsOn_eq_iff, pairLaw_joint] at hpos ⊢
    exact hd _ _ hpos
  have hr : |Real.log (spinMass μ hu u * spinMass μ hv v / pairLaw μ hu hv u v)| ≤ K := by
    rw [← inv_div, Real.log_inv, abs_neg]
    exact hl
  obtain ⟨hlow, hupp⟩ := abs_le.mp hr
  have hp := div_pos (mul_pos hf hg) hpos
  unfold productTilt
  rw [mul_comm (μ σ)]
  exact ⟨mul_le_mul_of_nonneg_right ((Real.le_log_iff_exp_le hp).mp hlow) (hμ σ).le,
    mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp hp).mp hupp) (hμ σ).le⟩

end

end CriticalGlauber
