-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic
public import CriticalGlauber.Defs.Entropy
public import CriticalGlauber.Proofs.TwoBlock
public import CriticalGlauber.Proofs.Closure
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Tactic.Linarith

/-!
# Block comparison

For the Ising measure `μ` on a nonempty finite `Λ` and two blocks `B₁, B₂`, suppose the
correlation of every centred function of the spins off `B₂` with every centred function of the
spins off `B₁` is at most `κ ≥ 0` times the product of their norms, and `g ≥ 0` is at most the
spectral gap of every conditional measure on `Λ ∩ B₁` and on `Λ ∩ B₂`. Then the spectral gap of
`μ` is at least `(1 - κ) g / 2`.

The proof: conditioning `μ` on the spins off `B` gives the Ising measure on `Λ ∩ B`, whose
Dirichlet form is a sum of the same single-site conditional variances as under `μ`. So the gap
bound inside the block gives `g Var_B(f) ≤ ∑_{x ∈ Λ ∩ B} μ[Var_x(f) | spins off B]`. Averaging
over `μ` gives `g μ[Var_B(f)] ≤ 𝓔(f, f)`, and the two-block bound
`(1 - κ) Var_μ(f) ≤ μ[Var_{B₁}(f)] + μ[Var_{B₂}(f)]` finishes the argument.

We also prove that the bilinear Dirichlet form on the diagonal is the Dirichlet form.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

section Generic

variable {Ω : Type*} [Fintype Ω]

theorem h6_expect_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (u : Ω → ℝ) (hu : ∀ ω, 0 ≤ u ω) :
    0 ≤ expect μ u :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hμ ω) (hu ω)

theorem h6_expect_mono (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {u v : Ω → ℝ}
    (huv : ∀ ω, u ω ≤ v ω) : expect μ u ≤ expect μ v :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (huv ω) (hμ ω)

theorem h6_variance_nonneg (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (f : Ω → ℝ) :
    0 ≤ variance μ f :=
  h6_expect_nonneg μ hμ _ fun _ => sq_nonneg _

theorem h6_expect_const_mul (μ : Ω → ℝ) (c : ℝ) (u : Ω → ℝ) :
    expect μ (fun ω => c * u ω) = c * expect μ u := by
  unfold expect
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem h6_expect_sum {ι : Type*} (μ : Ω → ℝ) (s : Finset ι) (u : ι → Ω → ℝ) :
    expect μ (fun ω => ∑ i ∈ s, u i ω) = ∑ i ∈ s, expect μ (u i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end Generic

variable {Λ : Finset Site}

theorem h6_condMeasure_nonneg (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (A : Finset Site)
    (σ τ : Config Λ) : 0 ≤ condMeasure μ A σ τ := by
  unfold condMeasure
  split_ifs
  · exact div_nonneg (hμ τ) (Finset.sum_nonneg fun ρ _ => hμ ρ)
  · exact le_refl 0

theorem h6_condVar_nonneg (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (A : Finset Site)
    (f : Config Λ → ℝ) (σ : Config Λ) : 0 ≤ condVar μ A f σ :=
  h6_variance_nonneg _ (h6_condMeasure_nonneg μ hμ A σ) f

theorem h6_dirichletForm_nonneg (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (f : Config Λ → ℝ) : 0 ≤ dirichletForm μ f :=
  Finset.sum_nonneg fun x _ => h6_expect_nonneg μ hμ _ (h6_condVar_nonneg μ hμ {x} f)

/-- A lower bound `g` on the spectral gap gives the Poincaré inequality `g Var ≤ 𝓔`. -/
theorem h6_gap_poincare (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 ≤ μ σ) (g : ℝ)
    (hg : g ≤ spectralGap μ) (f : Config Λ → ℝ) :
    g * variance μ f ≤ dirichletForm μ f := by
  by_cases hV : variance μ f = 0
  · rw [hV, mul_zero]
    exact h6_dirichletForm_nonneg μ hμ f
  · have hVpos : 0 < variance μ f := lt_of_le_of_ne (h6_variance_nonneg μ hμ f) (Ne.symm hV)
    have hbdd : BddBelow (Set.range fun F : {F : Config Λ → ℝ // variance μ F ≠ 0} =>
        dirichletForm μ F.1 / variance μ F.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨F, rfl⟩
      exact div_nonneg (h6_dirichletForm_nonneg μ hμ F.1) (h6_variance_nonneg μ hμ F.1)
    have hle : spectralGap μ ≤ dirichletForm μ f / variance μ f :=
      ciInf_le hbdd (⟨f, hV⟩ : {F : Config Λ → ℝ // variance μ F ≠ 0})
    exact (le_div_iff₀ hVpos).mp (hg.trans hle)

/-- Inside one block, at a fixed configuration `σ` off `B`:
`g Var_B(f)(σ) ≤ ∑_{x ∈ Λ ∩ B} μ[Var_x(f) | spins of σ off B]`. -/
theorem h6_block_pointwise (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (B : Finset Site)
    (g : ℝ) (σ : Config Λ)
    (hg : g ≤ spectralGap (isingMeasure (Λ ∩ B) J h (extend σ η))) (f : Config Λ → ℝ) :
    g * condVar (isingMeasure Λ J h η) B f σ ≤
      ∑ x ∈ Λ ∩ B, expect (condMeasure (isingMeasure Λ J h η) B σ)
        (condVar (isingMeasure Λ J h η) {x} f) := by
  have hpo := h6_gap_poincare (isingMeasure (Λ ∩ B) J h (extend σ η))
    (fun ρ => (h4_isingMeasure_pos J h _ ρ).le) g hg (fun ρ => f (h4_glue B σ ρ))
  show g * variance (condMeasure (isingMeasure Λ J h η) B σ) f ≤ _
  rw [h4_variance_cond B J h η σ f]
  refine hpo.trans (le_of_eq ?_)
  unfold dirichletForm
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h4_expect_cond B J h η σ]
  congr 1
  funext ρ
  exact h4_condVar_cond B J h η σ f x (Finset.mem_inter.1 hx).2 ρ

/-- Averaged over `μ`: `g μ[Var_B(f)] ≤ 𝓔(f, f)`. -/
theorem h6_block (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (B : Finset Site) (g : ℝ)
    (hg : ∀ σ : Config Λ, g ≤ spectralGap (isingMeasure (Λ ∩ B) J h (extend σ η)))
    (f : Config Λ → ℝ) :
    g * expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) B f) ≤
      dirichletForm (isingMeasure Λ J h η) f := by
  have hμ : ∀ σ, 0 < isingMeasure Λ J h η σ := h4_isingMeasure_pos J h η
  have hμ' : ∀ σ, 0 ≤ isingMeasure Λ J h η σ := fun σ => (hμ σ).le
  calc g * expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) B f)
      = expect (isingMeasure Λ J h η)
          (fun σ => g * condVar (isingMeasure Λ J h η) B f σ) :=
        (h6_expect_const_mul _ g _).symm
    _ ≤ expect (isingMeasure Λ J h η) (fun σ => ∑ x ∈ Λ ∩ B,
          expect (condMeasure (isingMeasure Λ J h η) B σ)
            (condVar (isingMeasure Λ J h η) {x} f)) :=
        h6_expect_mono _ hμ' fun σ => h6_block_pointwise J h η B g σ (hg σ) f
    _ = ∑ x ∈ Λ ∩ B, expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) {x} f) := by
        rw [h6_expect_sum (isingMeasure Λ J h η) (Λ ∩ B) (fun x σ =>
          expect (condMeasure (isingMeasure Λ J h η) B σ) (condVar (isingMeasure Λ J h η) {x} f))]
        exact Finset.sum_congr rfl fun x _ =>
          h2_tower (isingMeasure Λ J h η) hμ B (condVar (isingMeasure Λ J h η) {x} f)
    _ ≤ ∑ x ∈ Λ, expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) {x} f) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          fun x _ _ => h6_expect_nonneg _ hμ' _ (h6_condVar_nonneg _ hμ' {x} f)
    _ = dirichletForm (isingMeasure Λ J h η) f := rfl

/-- For a measure with full support on the configurations of a nonempty `Λ`, some function has
nonzero variance (the spin indicator at one site). -/
theorem h6_exists_variance_ne_zero (hne : Λ.Nonempty) (μ : Config Λ → ℝ)
    (hμ : ∀ σ, 0 < μ σ) : Nonempty {f : Config Λ → ℝ // variance μ f ≠ 0} := by
  obtain ⟨x₀, hx₀⟩ := hne
  let f : Config Λ → ℝ := fun σ => if σ ⟨x₀, hx₀⟩ then 1 else 0
  refine ⟨⟨f, fun hV => ?_⟩⟩
  have hconst : ∀ σ, f σ = expect μ f := by
    intro σ
    have hterms : ∀ τ ∈ (Finset.univ : Finset (Config Λ)),
        μ τ * (f τ - expect μ f) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun τ _ => mul_nonneg (hμ τ).le (sq_nonneg (f τ - expect μ f)))).1 hV
    have hsq : (f σ - expect μ f) ^ 2 = 0 :=
      (mul_eq_zero.1 (hterms σ (Finset.mem_univ σ))).resolve_left (hμ σ).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hsq)
  have h1 : f (fun _ => true) = 1 := by simp [f]
  have h0 : f (fun _ => false) = 0 := by simp [f]
  have e1 := hconst (fun _ => true)
  have e0 := hconst (fun _ => false)
  linarith

theorem lem_3_3_proof (Λ : Finset Site) (hne : Λ.Nonempty) (J : Couplings) (h : Site → ℝ)
    (η : Site → Bool) (B₁ B₂ : Finset Site) (hcover : Λ ⊆ B₁ ∪ B₂) (κ : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : ∀ a b : Config Λ → ℝ, DependsOn (Λ \ B₂) a → DependsOn (Λ \ B₁) b →
      expect (isingMeasure Λ J h η) a = 0 → expect (isingMeasure Λ J h η) b = 0 →
      expect (isingMeasure Λ J h η) (fun σ => a σ * b σ) ≤
        κ * Real.sqrt (expect (isingMeasure Λ J h η) fun σ => a σ ^ 2) *
          Real.sqrt (expect (isingMeasure Λ J h η) fun σ => b σ ^ 2))
    (g : ℝ) (hg0 : 0 ≤ g)
    (hg : ∀ σ : Config Λ, g ≤ spectralGap (isingMeasure (Λ ∩ B₁) J h (extend σ η)) ∧
      g ≤ spectralGap (isingMeasure (Λ ∩ B₂) J h (extend σ η))) :
    (1 - κ) / 2 * g ≤ spectralGap (isingMeasure Λ J h η) := by
  have hμ : ∀ σ, 0 < isingMeasure Λ J h η σ := h4_isingMeasure_pos J h η
  have := h6_exists_variance_ne_zero hne _ hμ
  refine le_ciInf fun F => ?_
  have hVpos : 0 < variance (isingMeasure Λ J h η) F.1 :=
    lt_of_le_of_ne (h6_variance_nonneg _ (fun σ => (hμ σ).le) F.1) (Ne.symm F.2)
  rw [le_div_iff₀ hVpos]
  have h32 := lem_3_2_proof _ hμ (h4_isingMeasure_sum Λ J h η) B₁ B₂ hcover κ hκ0 hκ F.1
  have hb1 := h6_block J h η B₁ g (fun σ => (hg σ).1) F.1
  have hb2 := h6_block J h η B₂ g (fun σ => (hg σ).2) F.1
  have hmul := mul_le_mul_of_nonneg_left h32 hg0
  nlinarith

theorem dirichletPair_self_proof {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) :
    dirichletPair μ f f = dirichletForm μ f := by
  unfold dirichletPair dirichletForm
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  funext σ
  simp only [condCov, condVar, covariance, variance, sq]

end CriticalGlauber
