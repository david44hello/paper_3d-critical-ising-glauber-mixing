-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Closure
public import CriticalGlauber.Proofs.Geometry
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

/-! We use the squared-error version of the block argument, cutting all the way
to one site. Keeping the sum of side lengths as the induction parameter lets
one power absorb the loss at every scale. -/

theorem fiber_mass_pos {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (A : Finset Site) (σ : Config Λ) : 0 < ∑ τ ∈ fiber A σ, μ τ :=
  sum_pos (fun τ _ => hμ τ) ⟨σ, h2_self_mem_fiber A σ⟩

theorem expect_cond {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (A : Finset Site) (g : Config Λ → ℝ) :
    expect μ (fun σ => expect (condMeasure μ A σ) g) = expect μ g :=
  h2_tower μ hμ A g

theorem expect_mono {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    {f g : Config Λ → ℝ} (hfg : ∀ σ, f σ ≤ g σ) : expect μ f ≤ expect μ g :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hfg σ) (hμ σ).le

theorem condVar_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (A : Finset Site) (f : Config Λ → ℝ) (σ : Config Λ) : 0 ≤ condVar μ A f σ := by
  unfold condVar variance expect
  refine sum_nonneg fun τ _ => mul_nonneg ?_ (sq_nonneg _)
  unfold condMeasure
  split
  · exact (div_pos (hμ τ) (fiber_mass_pos hμ A σ)).le
  · exact le_rfl

theorem dirichlet_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (f : Config Λ → ℝ) : 0 ≤ dirichletForm μ f :=
  sum_nonneg fun x _ => sum_nonneg fun σ _ =>
    mul_nonneg (hμ σ).le (condVar_nonneg hμ {x} f σ)

theorem expect_const_mul_sum (μ : Config Λ → ℝ) (c : ℝ) (A : Finset Site)
    (g : Site → Config Λ → ℝ) :
    expect μ (fun σ => c * ∑ x ∈ A, g x σ) = c * ∑ x ∈ A, expect μ (g x) := by
  unfold expect
  rw [sum_comm (s := A)]
  simp only [mul_sum, mul_left_comm c]

/-- Integrating the bound in a child preserves the single-site costs exactly. -/
theorem conditional_cost {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (A : Finset Site)
    (f : Config Λ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hchild : ∀ σ, condVar μ A f σ ≤
      c * ∑ x ∈ Λ ∩ A, expect (condMeasure μ A σ) (condVar μ {x} f)) :
    expect μ (condVar μ A f) ≤ c * dirichletForm μ f := by
  refine (expect_mono hμ hchild).trans ?_
  rw [expect_const_mul_sum μ c (Λ ∩ A) (fun x σ => expect (condMeasure μ A σ) (condVar μ {x} f))]
  refine mul_le_mul_of_nonneg_left ?_ hc
  simp_rw [expect_cond hμ]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_left fun x _ _ =>
    sum_nonneg fun σ _ => mul_nonneg (hμ σ).le (condVar_nonneg hμ {x} f σ)

/-- Apply a Poincaré inequality on the smaller volume to every pinned boundary. -/
theorem ising_child_cost (A : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (f : Config Λ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (ih : ∀ ξ : Site → Bool, ∀ g : Config (Λ ∩ A) → ℝ,
      variance (isingMeasure (Λ ∩ A) J h ξ) g ≤ c * dirichletForm (isingMeasure (Λ ∩ A) J h ξ) g) :
    expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) A f) ≤
      c * dirichletForm (isingMeasure Λ J h η) f := by
  apply conditional_cost (fun σ => h4_isingMeasure_pos J h η σ) A f c hc
  intro σ
  rw [condVar, h4_variance_cond]
  refine (ih (extend σ η) (fun ρ => f (h4_glue A σ ρ))).trans_eq ?_
  unfold dirichletForm
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [h4_expect_cond]
  exact congrArg (expect _) (funext (h4_condVar_cond A J h η σ f x (mem_inter.mp hx).2))

theorem variance_small {μ : Config Λ → ℝ} (hμ1 : ∑ σ, μ σ = 1)
    (hcard : Λ.card ≤ 1) (f : Config Λ → ℝ) :
    variance μ f = dirichletForm μ f := by
  rcases eq_empty_or_nonempty Λ with h | ⟨x, hx⟩
  · have he : ∀ σ, f σ = expect μ f := by
      intro σ
      unfold expect
      have heq : ∀ τ, f τ = f σ := fun τ => congrArg f (funext fun y =>
        False.elim (notMem_empty y.val (h ▸ y.property)))
      simp_rw [heq]
      rw [← sum_mul, hμ1, one_mul]
    have hz : (fun σ => (f σ - expect μ f) ^ 2) = (fun _ => (0 : ℝ)) := by
      funext σ
      rw [← he σ, sub_self, zero_pow (by decide : 2 ≠ 0)]
    unfold variance
    rw [hz]
    subst Λ
    simp [dirichletForm, expect]
  · have hs : Λ = {x} := by
      ext y
      exact ⟨fun hy => mem_singleton.mpr (card_le_one_iff.mp hcard hy hx),
        fun hy => (mem_singleton.mp hy).symm ▸ hx⟩
    have he : ∀ σ : Config Λ, condMeasure μ {x} σ = μ := by
      intro σ
      have hf : fiber {x} σ = univ := by
        ext τ
        exact iff_of_true ((h4_mem_fiber_iff _ _ _).mpr fun y hy =>
          (hy (hs ▸ y.property)).elim) (mem_univ _)
      funext τ
      simp [condMeasure, hf, hμ1]
    unfold dirichletForm
    rw [sum_eq_single_of_mem x hx (fun y hy hne =>
      (hne (card_le_one_iff.mp hcard hy hx)).elim)]
    simp only [condVar, he, expect]
    rw [← sum_mul, hμ1, one_mul]


/-- Only one pair of aspect-ratio constants is needed throughout the recursion. -/
def CutBound (βc K : ℝ) : Prop :=
  ∀ (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool),
    CouplingsBetween J βc → ∀ n : ℕ, ∀ d : Cut Λ n,
      ∀ b e, 0 < jointProb (isingMeasure Λ J h η) (Λ \ d.right) (Λ \ d.left) b e →
        |Real.log (jointProb (isingMeasure Λ J h η) (Λ \ d.right) (Λ \ d.left) b e /
          (marginalProb (isingMeasure Λ J h η) (Λ \ d.right) b *
            marginalProb (isingMeasure Λ J h η) (Λ \ d.left) e))| ≤ K

theorem exists_cut_bound {βc : ℝ} (hHuang : HuangDecoupling βc) :
    ∃ K, 0 ≤ K ∧ CutBound βc K := by
  obtain ⟨K, hK⟩ := hHuang (1 / 4) 1 (by norm_num) (by norm_num)
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro Λ J h η hJ n d b e hbe
  refine le_trans ?_ (le_max_left K 0)
  apply hK Λ J h η hJ _ _ sdiff_subset sdiff_subset d.scale ?_ ?_ ?_ b e hbe
  · exact_mod_cast d.scale_pos
  · intro x hx y hy
    rw [one_mul]
    exact_mod_cast d.diameter x hx y hy
  · intro x hx y hy
    have : (d.scale : ℝ) ≤ 4 * supDist x y := by exact_mod_cast d.separation x hx y hy
    linarith

theorem rectangle_poincare {βc K : ℝ} (hK : 0 ≤ K) (hd : CutBound βc K)
    (p : ℕ) (hp : ∀ m n : ℕ, 12 * m ≤ 11 * n → 2 * (m : ℝ) ^ p ≤ Real.exp (-K) * (n : ℝ) ^ p)
    (J : Couplings) (h : Site → ℝ) (hJ : CouplingsBetween J βc)
    (n : ℕ) (hr : InRectangle Λ n) (η : Site → Bool) (f : Config Λ → ℝ) :
    variance (isingMeasure Λ J h η) f ≤
      (n : ℝ) ^ p * dirichletForm (isingMeasure Λ J h η) f := by
  induction n using Nat.strong_induction_on generalizing Λ η with
  | h n ih =>
    let μ := isingMeasure Λ J h η
    have hμ : ∀ σ, 0 < μ σ := fun σ => h4_isingMeasure_pos J h η σ
    have hμ1 : ∑ σ, μ σ = 1 := h4_isingMeasure_sum Λ J h η
    have hE := dirichlet_nonneg hμ f
    by_cases hb : Λ.card ≤ 1
    · rw [variance_small hμ1 hb]
      exact le_mul_of_one_le_left hE (one_le_pow₀ (by exact_mod_cast hr.1))
    obtain ⟨d⟩ := rectangle_cut hr (lt_of_not_ge hb)
    have hs := variance_split hμ hμ1 d.left d.right d.cover hK (hd Λ J h η hJ n d) f
    have hc (A : Finset Site) (ha : InRectangle (Λ ∩ A) d.size) :
        expect μ (condVar μ A f) ≤ (d.size : ℝ) ^ p * dirichletForm μ f :=
      ising_child_cost A J h η f _ (by positivity) (ih d.size d.smaller ha)
    apply le_of_mul_le_mul_left _ (Real.exp_pos (-K))
    refine hs.trans ((add_le_add (hc _ d.left_rect) (hc _ d.right_rect)).trans ?_)
    rw [← two_mul, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _ _ d.shrink) hE

theorem thm_1_1_1_poincare_proof (βc : ℝ) (hHuang : HuangDecoupling βc) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L →
      ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
        ∀ f : Config Λ → ℝ,
          variance (isingMeasure Λ J h η) f ≤ (L : ℝ) ^ C * dirichletForm (isingMeasure Λ J h η) f := by
  obtain ⟨K, hK, hd⟩ := exists_cut_bound hHuang
  obtain ⟨p, hp⟩ := power_cost _ (Real.exp_pos (-K))
  refine ⟨↑(3 * p), ?_⟩
  intro L hL a Λ hΛ J h η hJ f
  refine (rectangle_poincare hK hd p hp J h hJ _ (box_rectangle a L hL hΛ) η f).trans ?_
  exact mul_le_mul_of_nonneg_right (cube_cost L p hL)
    (dirichlet_nonneg (fun σ => h4_isingMeasure_pos J h η σ) f)

/-- The infimum defining the gap has a nonempty domain. -/
theorem test_function_exists (hΛ : Λ.Nonempty) {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) :
    Nonempty {f : Config Λ → ℝ // variance μ f ≠ 0} := by
  obtain ⟨x, hx⟩ := hΛ
  let f := fun σ : Config Λ => spin (σ ⟨x, hx⟩)
  refine ⟨f, ?_⟩
  intro he
  have heq (σ : Config Λ) : f σ = expect μ f := by
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun τ (_ : τ ∈ univ) => mul_nonneg (hμ τ).le (sq_nonneg (f τ - expect μ f)))).mp he σ
        (mem_univ σ)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hμ σ).ne'))
  have hbad := (heq (fun _ => true)).trans (heq (fun _ => false)).symm
  norm_num [f, spin] at hbad

theorem thm_1_1_1_proof (βc : ℝ) (hHuang : HuangDecoupling βc) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
      ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
        (L : ℝ) ^ (-C) ≤ spectralGap (isingMeasure Λ J h η) := by
  obtain ⟨C, hc⟩ := thm_1_1_1_poincare_proof βc hHuang
  refine ⟨C, ?_⟩
  intro L hL a Λ hΛ hne J h η hJ
  let μ := isingMeasure Λ J h η
  have hμ : ∀ σ, 0 < μ σ := fun σ => h4_isingMeasure_pos J h η σ
  have := test_function_exists hne hμ
  have hL' : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine le_ciInf fun f => ?_
  have hv : 0 < variance μ f.val := lt_of_le_of_ne
    (sum_nonneg fun σ _ => mul_nonneg (hμ σ).le (sq_nonneg _)) (Ne.symm f.property)
  rw [le_div_iff₀ hv, Real.rpow_neg hL'.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hL' C)]
  exact hc L hL a Λ hΛ J h η hJ f.val

end

end CriticalGlauber
