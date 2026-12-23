-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Doeblin
public import CriticalGlauber.Proofs.TwoBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! Push the law onto the two observed spin blocks before applying the correlation bound.
All atoms of the joint law have positive weight, even when a block is empty. -/

variable {U V : Finset Site}

/-- Restrict a configuration to the sites that are still free. -/
def spinsOn (sub : Γ ⊆ Λ) (σ : Config Λ) : Config Γ :=
  fun x => σ ⟨x, sub x.property⟩

/-- Insert the free spins, retaining the reference spins elsewhere. -/
def paste (σ : Config Λ) (ρ : Config Γ) : Config Λ :=
  fun x => if hx : x.val ∈ Γ then ρ ⟨x, hx⟩ else σ x

@[simp] theorem spinsOn_paste (sub : Γ ⊆ Λ) (σ : Config Λ) (ρ : Config Γ) :
    spinsOn sub (paste σ ρ) = ρ := by
  funext x
  simp [spinsOn, paste, x.property]

theorem spinsOn_eq_iff (hu : U ⊆ Λ) (σ : Config Λ) (u : Config U) :
    spinsOn hu σ = u ↔ ∀ x : Λ, (x : Site) ∈ U → σ x = extend u (fun _ => false) x := by
  constructor
  · rintro rfl x hx
    simp [extend, hx, spinsOn]
  · intro hh
    funext x
    simpa [spinsOn, extend, x.property] using hh ⟨x, hu x.property⟩ x.property

def pairLaw (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ) (u : Config U) (v : Config V) : ℝ :=
  ∑ σ ∈ univ.filter (fun σ => spinsOn hu σ = u ∧ spinsOn hv σ = v), μ σ

theorem pairLaw_joint (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (u : Config U) (v : Config V) :
    pairLaw μ hu hv u v = jointProb μ U V (extend u (fun _ => false)) (extend v (fun _ => false)) := by
  simp only [pairLaw, jointProb, spinsOn_eq_iff]

theorem pairLaw_pos {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hsep : Disjoint U V) (u : Config U) (v : Config V) : 0 < pairLaw μ hu hv u v := by
  unfold pairLaw
  refine sum_pos (fun σ _ => hμ σ) ⟨paste (paste (fun _ => false) v) u, ?_⟩
  refine mem_filter.mpr ⟨mem_univ _, spinsOn_paste hu _ _, ?_⟩
  funext x
  have hn : x.val ∉ U := fun hx => disjoint_left.mp hsep hx x.property
  simp [spinsOn, paste, hn, x.property]

theorem pairLaw_fst (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ) (u : Config U) :
    ∑ v, pairLaw μ hu hv u v = ∑ σ ∈ univ.filter (fun σ => spinsOn hu σ = u), μ σ := by
  simpa only [pairLaw, filter_filter] using
    sum_fiberwise (univ.filter fun σ => spinsOn hu σ = u) (spinsOn hv) μ

theorem pairLaw_snd (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ) (v : Config V) :
    ∑ u, pairLaw μ hu hv u v = ∑ σ ∈ univ.filter (fun σ => spinsOn hv σ = v), μ σ := by
  simpa only [pairLaw, filter_filter, and_comm] using
    sum_fiberwise (univ.filter fun σ => spinsOn hv σ = v) (spinsOn hu) μ

theorem expect_spinsOn (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (φ : Config U → ℝ) :
    ∑ u, (∑ σ ∈ univ.filter (fun σ => spinsOn hu σ = u), μ σ) * φ u =
      expect μ (fun σ => φ (spinsOn hu σ)) := by
  unfold expect
  rw [← sum_fiberwise univ (spinsOn hu) (fun σ => μ σ * φ (spinsOn hu σ))]
  apply sum_congr rfl
  intro u _
  rw [sum_mul]
  exact sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]

theorem expect_pairLaw (μ : Config Λ → ℝ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (φ : Config U → ℝ) (ψ : Config V → ℝ) :
    ∑ u, ∑ v, pairLaw μ hu hv u v * φ u * ψ v =
      expect μ (fun σ => φ (spinsOn hu σ) * ψ (spinsOn hv σ)) := by
  let g := fun σ => μ σ * (φ (spinsOn hu σ) * ψ (spinsOn hv σ))
  change _ = ∑ σ, g σ
  rw [← sum_fiberwise univ (spinsOn hu) g]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_fiberwise _ (spinsOn hv) g]
  refine sum_congr rfl fun v _ => ?_
  simp only [pairLaw, filter_filter, sum_mul]
  refine sum_congr rfl fun σ hσ => ?_
  obtain ⟨he, he'⟩ := (mem_filter.mp hσ).2
  simp only [g, he, he', mul_assoc]

theorem depends_factor {a : Config Λ → ℝ} (hu : U ⊆ Λ) (ha : DependsOn U a) :
    ∃ φ : Config U → ℝ, ∀ σ, φ (spinsOn hu σ) = a σ := by
  refine ⟨fun u => a (paste (fun _ => false) u), fun σ => ha _ _ ?_⟩
  intro x hx
  simp [paste, hx, spinsOn]

/-- Lower half of the density bound, expressed for spins on separated blocks. -/
theorem pairLaw_lower {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hu : U ⊆ Λ) (hv : V ⊆ Λ)
    (hsep : Disjoint U V) {K : ℝ}
    (hd : ∀ b e, 0 < jointProb μ U V b e →
      |Real.log (jointProb μ U V b e / (marginalProb μ U b * marginalProb μ V e))| ≤ K)
    (u : Config U) (v : Config V) :
    Real.exp (-K) * ((∑ y, pairLaw μ hu hv u y) * ∑ x, pairLaw μ hu hv x v) ≤ pairLaw μ hu hv u v := by
  have hp := pairLaw_pos hμ hu hv hsep u v
  have hf : 0 < ∑ y, pairLaw μ hu hv u y :=
    sum_pos (fun y _ => pairLaw_pos hμ hu hv hsep u y) univ_nonempty
  have hs : 0 < ∑ x, pairLaw μ hu hv x v :=
    sum_pos (fun x _ => pairLaw_pos hμ hu hv hsep x v) univ_nonempty
  rw [← le_div_iff₀ (mul_pos hf hs), ← Real.le_log_iff_exp_le (div_pos hp (mul_pos hf hs))]
  rw [pairLaw_fst, pairLaw_snd]
  simp only [pairLaw_joint, spinsOn_eq_iff] at hp ⊢
  exact (abs_le.mp (hd _ _ hp)).1

theorem separated_corr {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hu : U ⊆ Λ) (hv : V ⊆ Λ) (hsep : Disjoint U V) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ b e, 0 < jointProb μ U V b e →
      |Real.log (jointProb μ U V b e / (marginalProb μ U b * marginalProb μ V e))| ≤ K)
    (a b : Config Λ → ℝ) (ha : DependsOn U a) (hb : DependsOn V b)
    (ha0 : expect μ a = 0) (hb0 : expect μ b = 0) :
    expect μ (fun σ => a σ * b σ) ≤
      (1 - Real.exp (-K)) * Real.sqrt (expect μ fun σ => a σ ^ 2) *
        Real.sqrt (expect μ fun σ => b σ ^ 2) := by
  obtain ⟨φ, hφ⟩ := depends_factor hu ha
  obtain ⟨ψ, hψ⟩ := depends_factor hv hb
  have hp1 : ∑ u, ∑ v, pairLaw μ hu hv u v = 1 := by
    simp_rw [pairLaw_fst]
    rw [sum_fiberwise, hμ1]
  have hφ0 : ∑ u, (∑ v, pairLaw μ hu hv u v) * φ u = 0 := by
    simp_rw [pairLaw_fst, expect_spinsOn, hφ]
    exact ha0
  have hψ0 : ∑ v, (∑ u, pairLaw μ hu hv u v) * ψ v = 0 := by
    simp_rw [pairLaw_snd, expect_spinsOn, hψ]
    exact hb0
  have hc := lem_3_1_maxCorr_proof (pairLaw μ hu hv)
    (fun u v => (pairLaw_pos hμ hu hv hsep u v).le) hp1 K hK
    (pairLaw_lower hμ hu hv hsep hd) φ ψ hφ0 hψ0
  rw [expect_pairLaw] at hc
  simp_rw [pairLaw_fst, pairLaw_snd] at hc
  rw [expect_spinsOn μ hu (fun u => φ u ^ 2), expect_spinsOn μ hv (fun v => ψ v ^ 2)] at hc
  simpa only [hφ, hψ] using hc


theorem variance_split {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (A B : Finset Site) (hcov : Λ ⊆ A ∪ B) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ b e, 0 < jointProb μ (Λ \ B) (Λ \ A) b e →
      |Real.log (jointProb μ (Λ \ B) (Λ \ A) b e /
        (marginalProb μ (Λ \ B) b * marginalProb μ (Λ \ A) e))| ≤ K)
    (f : Config Λ → ℝ) :
    Real.exp (-K) * variance μ f ≤ expect μ (condVar μ A f) + expect μ (condVar μ B f) := by
  have hs : Disjoint (Λ \ B) (Λ \ A) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨hxΛ, hxB⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (hcov hxΛ)).elim (mem_sdiff.mp hy).2 hxB
  have hκ : 0 ≤ 1 - Real.exp (-K) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hK))
  simpa only [sub_sub_cancel] using
    lem_3_2_proof μ hμ hμ1 A B hcov _ hκ
      (separated_corr hμ hμ1 sdiff_subset sdiff_subset hs hK hd) f

end

end CriticalGlauber
