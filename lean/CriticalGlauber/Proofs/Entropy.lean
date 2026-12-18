-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.EntropySplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! # From two blocks to single sites

The same cuts as for the spectral gap suffice. The entropy comparison
uses both sides of the density estimate. -/

def singleEnt (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
  ∑ x ∈ Λ, expect μ (localEnt μ {x} f)

theorem site_entropy_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (x : Site) {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ expect μ (localEnt μ {x} f) :=
  mean_nonneg (fun τ => (hμ τ).le) fun σ =>
    entropy_nonneg (cond_nonneg hμ {x} σ) (h2_sum_condMeasure μ hμ {x} σ) hf

theorem singleEnt_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ singleEnt μ f :=
  sum_nonneg fun x _ => site_entropy_nonneg hμ x hf

theorem singleEnt_le_pair {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    {f : Config Λ → ℝ} (hf : ∀ σ, 0 < f σ) :
    singleEnt μ f ≤ dirichletPair μ f (fun σ => Real.log (f σ)) :=
  sum_le_sum fun x _ => expect_mono hμ fun σ =>
    entropy_le_cov (cond_nonneg hμ {x} σ) (h2_sum_condMeasure μ hμ {x} σ) hf

theorem localEnt_glue (A : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) (f : Config Λ → ℝ) (x : Site) (hx : x ∈ A) (ρ : Config (Λ ∩ A)) :
    localEnt (isingMeasure (Λ ∩ A) J h (extend σ η)) {x} (fun τ => f (h4_glue A σ τ)) ρ =
      localEnt (isingMeasure Λ J h η) {x} f (h4_glue A σ ρ) := by
  have hsub : ({x} : Finset Site) ⊆ A := singleton_subset_iff.mpr hx
  have he (g : Config Λ → ℝ) :
      expect (condMeasure (isingMeasure Λ J h η) {x} (h4_glue A σ ρ)) g =
        expect (condMeasure (isingMeasure (Λ ∩ A) J h (extend σ η)) {x} ρ)
          (fun τ => g (h4_glue A σ τ)) := by
    refine h4_expect_transfer A σ _ _ (fun τ ht => ?_)
      (h4_condMeasure_glue_sub A J h η σ {x} hsub ρ) g
    exact h4_condMeasure_zero _ _ _ _ (fun hh => ht (h4_fiber_glue_subset A σ ρ _ hsub hh))
  unfold localEnt entropy
  rw [he f, he (fun τ => f τ * Real.log (f τ))]

theorem child_entropy (A : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (f : Config Λ → ℝ) (hf : ∀ σ, 0 ≤ f σ) (c : ℝ) (hc : 0 ≤ c)
    (ih : ∀ ξ : Site → Bool, ∀ g : Config (Λ ∩ A) → ℝ, (∀ ρ, 0 ≤ g ρ) →
      entropy (isingMeasure (Λ ∩ A) J h ξ) g ≤ c * singleEnt (isingMeasure (Λ ∩ A) J h ξ) g) :
    expect (isingMeasure Λ J h η) (localEnt (isingMeasure Λ J h η) A f) ≤
      c * singleEnt (isingMeasure Λ J h η) f := by
  let μ := isingMeasure Λ J h η
  have hμ : ∀ σ, 0 < μ σ := fun σ => h4_isingMeasure_pos J h η σ
  have hchild (σ : Config Λ) :
      localEnt μ A f σ ≤ c * ∑ x ∈ Λ ∩ A, expect (condMeasure μ A σ) (localEnt μ {x} f) := by
    unfold μ localEnt entropy
    rw [h4_expect_cond A J h η σ f, h4_expect_cond A J h η σ (fun τ => f τ * Real.log (f τ))]
    refine (ih (extend σ η) (fun ρ => f (h4_glue A σ ρ)) (fun _ => hf _)).trans_eq ?_
    unfold singleEnt
    congr 1
    refine sum_congr rfl fun x hx => ?_
    rw [h4_expect_cond]
    exact congrArg (expect _) (funext (localEnt_glue A J h η σ f x (mem_inter.mp hx).2))
  refine (expect_mono hμ hchild).trans ?_
  rw [expect_const_mul_sum μ c (Λ ∩ A) (fun x σ => expect (condMeasure μ A σ) (localEnt μ {x} f))]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simp_rw [expect_cond hμ]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ => site_entropy_nonneg hμ x hf

theorem entropy_small {μ : Config Λ → ℝ} (hμ1 : ∑ σ, μ σ = 1)
    (hcard : Λ.card ≤ 1) (f : Config Λ → ℝ) :
    entropy μ f = singleEnt μ f := by
  rcases eq_empty_or_nonempty Λ with h | ⟨x, hx⟩
  · have he : ∀ σ, f σ = expect μ f := by
      intro σ
      unfold expect
      have heq : ∀ τ, f τ = f σ := fun τ => congrArg f (funext fun y =>
        False.elim (notMem_empty y.val (h ▸ y.property)))
      simp_rw [heq]
      rw [← sum_mul, hμ1, one_mul]
    rw [entropy_eq_loss hμ1]
    have hz : (fun σ => loss (f σ) (expect μ f)) = (fun _ => (0 : ℝ)) := by
      funext σ
      rw [← he σ]
      simp [loss]
    rw [hz]
    subst Λ
    simp [singleEnt, expect]
  · have hs : Λ = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (card_le_one_iff.mp hcard hy hx),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    have he : ∀ σ : Config Λ, condMeasure μ {x} σ = μ := by
      intro σ
      have hfr : fiber {x} σ = univ := by
        ext τ
        exact iff_of_true ((h4_mem_fiber_iff _ _ _).mpr fun y hy =>
          (hy (hs ▸ y.property)).elim) (mem_univ _)
      funext τ
      simp [condMeasure, hfr, hμ1]
    unfold singleEnt
    rw [sum_eq_single_of_mem x hx (fun y hy hne =>
      (hne (card_le_one_iff.mp hcard hy hx)).elim)]
    simp only [localEnt, he, expect]
    rw [← sum_mul, hμ1, one_mul]

theorem rectangle_entropy {βc K : ℝ} (hd : CutBound βc K)
    (p : ℕ) (hp : ∀ m n : ℕ, 12 * m ≤ 11 * n →
      2 * (m : ℝ) ^ p ≤ Real.exp (-(2*K)) * (n : ℝ) ^ p)
    (J : Couplings) (h : Site → ℝ) (hJ : CouplingsBetween J βc)
    (n : ℕ) (hr : InRectangle Λ n) (η : Site → Bool) (f : Config Λ → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    entropy (isingMeasure Λ J h η) f ≤
      (n : ℝ) ^ p * singleEnt (isingMeasure Λ J h η) f := by
  induction n using Nat.strong_induction_on generalizing Λ η with
  | h n ih =>
    let μ := isingMeasure Λ J h η
    have hμ : ∀ σ, 0 < μ σ := fun σ => h4_isingMeasure_pos J h η σ
    have hμ1 : ∑ σ, μ σ = 1 := h4_isingMeasure_sum Λ J h η
    have hE := singleEnt_nonneg hμ hf
    by_cases hb : Λ.card ≤ 1
    · rw [entropy_small hμ1 hb]
      exact le_mul_of_one_le_left hE (one_le_pow₀ (by exact_mod_cast hr.1))
    obtain ⟨d⟩ := rectangle_cut hr (lt_of_not_ge hb)
    have hs := entropy_split hμ hμ1 d.left d.right d.cover (hd Λ J h η hJ n d) hf
    have hc (A : Finset Site) (ha : InRectangle (Λ ∩ A) d.size) :
        expect μ (localEnt μ A f) ≤ (d.size : ℝ) ^ p * singleEnt μ f :=
      child_entropy A J h η f hf _ (by positivity) (ih d.size d.smaller ha)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-(2*K)))
    refine hs.trans ((add_le_add (hc _ d.left_rect) (hc _ d.right_rect)).trans ?_)
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _ _ d.shrink) hE

/-- Entropy factorization for all nonnegative functions on finite lattice subsets. -/
theorem prop_2_2_proof (βc : ℝ) (hHuang : HuangDecoupling βc) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L →
      ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
        ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) →
          entropy (isingMeasure Λ J h η) f ≤
            (L : ℝ) ^ C * ∑ x ∈ Λ, expect (isingMeasure Λ J h η)
              (fun σ => entropy (condMeasure (isingMeasure Λ J h η) {x} σ) f) := by
  obtain ⟨K, _, hd⟩ := exists_cut_bound hHuang
  obtain ⟨p, hp⟩ := power_cost _ (Real.exp_pos (-(2*K)))
  refine ⟨↑(3 * p), ?_⟩
  intro L hL a Λ hΛ J h η hJ f hf
  refine (rectangle_entropy hd p hp J h hJ _ (box_rectangle a L hL hΛ) η f hf).trans ?_
  exact mul_le_mul_of_nonneg_right (cube_cost L p hL)
    (singleEnt_nonneg (fun σ => h4_isingMeasure_pos J h η σ) hf)

theorem thm_1_1_2_proof (βc : ℝ) (hHuang : HuangDecoupling βc) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L →
      ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
        ∀ f : Config Λ → ℝ, (∀ σ, 0 < f σ) →
          entropy (isingMeasure Λ J h η) f ≤
            (L : ℝ) ^ C * dirichletPair (isingMeasure Λ J h η) f (fun σ => Real.log (f σ)) := by
  obtain ⟨C, hc⟩ := prop_2_2_proof βc hHuang
  refine ⟨C, ?_⟩
  intro L hL a Λ hΛ J h η hJ f hf
  refine (hc L hL a Λ hΛ J h η hJ f (fun σ => (hf σ).le)).trans ?_
  exact mul_le_mul_of_nonneg_left (singleEnt_le_pair (fun σ => h4_isingMeasure_pos J h η σ) hf)
    (Real.rpow_nonneg (Nat.cast_nonneg _) C)

end

end CriticalGlauber
