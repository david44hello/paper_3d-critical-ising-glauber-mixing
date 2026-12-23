-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Entropy
public import CriticalGlauber.Proofs.Poisson
public import CriticalGlauber.Proofs.Discrete

/-!
# Mixing from the entropy factorization with the sharp time (Section 2.4)

If the entropy factorizes with the constant `A` and every configuration has probability at least `exp (-B)`, then the law at
time `t` has total variation distance at most `√(B / 2) exp (-t / (2 A))` from equilibrium, for every start.

The proof follows the density of the discrete chain.  Its entropy falls by the factor `1 - 1 / (|Λ| A)` at each step
(`sharp_entropy_decay`), Pinsker's inequality (`sharp_pinsker`) turns the entropy into a distance, and the Poisson average of the
geometric rates gives the exponential in `t`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

/-! ### Pinsker's inequality for a density -/

section Pinsker

variable {Ω : Type*} [Fintype Ω] {ν : Ω → ℝ}

/-- Hoeffding's lemma for a law on a finite set: a function with values in `[0, 1]`, centred, has the exponential moment
`exp (s² / 8)` at most. -/
theorem sharp_hoeffding (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) {F : Ω → ℝ} (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) (s : ℝ) :
    expect ν (fun ω => Real.exp (s * (F ω - expect ν F))) ≤ Real.exp (s ^ 2 / 8) := by
  let mΩ : MeasurableSpace Ω := ⊤
  have hsing : MeasurableSingletonClass Ω := ⟨fun _ => trivial⟩
  let P : MeasureTheory.Measure Ω := ∑ ω, ENNReal.ofReal (ν ω) • MeasureTheory.Measure.dirac ω
  have hP : MeasureTheory.IsProbabilityMeasure P := by
    constructor
    simp only [P, MeasureTheory.Measure.coe_finsetSum, Finset.sum_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => hν ω, h1, ENNReal.ofReal_one]
  have hint (g : Ω → ℝ) : ∫ ω, g ω ∂P = expect ν g := by
    rw [MeasureTheory.integral_finsetSum_measure fun ω _ => ?_]
    · refine sum_congr rfl fun ω _ => ?_
      rw [MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, ENNReal.toReal_ofReal (hν ω), smul_eq_mul]
    · exact (MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hh := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (X := F) (a := 0) (b := 1)
    (measurable_from_top.aemeasurable) (Filter.Eventually.of_forall hF)).mgf_le s
  rw [ProbabilityTheory.mgf, hint, hint] at hh
  refine hh.trans_eq (congrArg Real.exp ?_)
  simp
  ring

/-- Pinsker's inequality: the means of a function with values in `[0, 1]` under a density `g` and under the law differ by at
most `√(Ent(g) / 2)`. -/
theorem sharp_pinsker (hν : ∀ ω, 0 ≤ ν ω) (h1 : ∑ ω, ν ω = 1) {g F : Ω → ℝ} (hg : ∀ ω, 0 ≤ g ω) (hg1 : expect ν g = 1)
    (hF : ∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) : |expect ν (fun ω => g ω * F ω) - expect ν F| ≤ √(entropy ν g / 2) := by
  set m := expect ν F with hm
  set d := expect ν (fun ω => g ω * F ω) - m with hd
  have hs (s : ℝ) : s * d ≤ entropy ν g + s ^ 2 / 8 := by
    have h0 : 0 ≤ ∑ ω, ν ω * loss (g ω) (Real.exp (s * (F ω - m) - s ^ 2 / 8)) :=
      sum_nonneg fun ω _ => mul_nonneg (hν ω) (loss_nonneg (hg ω) (Real.exp_pos _).le fun _ => Real.exp_pos _)
    have he (ω : Ω) : ν ω * loss (g ω) (Real.exp (s * (F ω - m) - s ^ 2 / 8)) =
        ν ω * (g ω * Real.log (g ω)) - s * (ν ω * (g ω * F ω)) + (s * m + s ^ 2 / 8 - 1) * (ν ω * g ω) +
          Real.exp (-(s ^ 2 / 8)) * (ν ω * Real.exp (s * (F ω - m))) := by
      rw [loss, Real.log_exp, sub_eq_add_neg (s * (F ω - m)), Real.exp_add]
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h0
    have h2 := mul_le_mul_of_nonneg_left (sharp_hoeffding hν h1 hF s) (Real.exp_pos (-(s ^ 2 / 8))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← hm] at h2
    have hg1' : ∑ ω, ν ω * g ω = 1 := hg1
    rw [hg1'] at h0
    rw [entropy, hg1, Real.log_one, mul_zero, sub_zero, hd]
    unfold expect at h2 ⊢
    linarith
  refine Real.abs_le_sqrt ?_
  linarith [hs (4 * d), show 4 * d * d = 4 * d ^ 2 by ring, show (4 * d) ^ 2 / 8 = 2 * d ^ 2 by ring]

end Pinsker

/-! ### The heat-bath step on densities -/

section Step

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

/-- The heat-bath step is self-adjoint. -/
theorem sharp_step_adjoint (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) :
    expect μ (fun σ => f σ * heatBathStep μ g σ) = expect μ (fun σ => heatBathStep μ f σ * g σ) := by
  have hx (x : Site) : ∑ σ, μ σ * (f σ * expect (condMeasure μ {x} σ) g) =
      ∑ σ, μ σ * (expect (condMeasure μ {x} σ) f * g σ) := by
    simp only [expect, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
    linear_combination f σ * g τ * h2_detailed_balance μ {x} σ τ
  simp only [expect, heatBathStep, div_mul_eq_mul_div, ← mul_div_assoc, ← Finset.sum_div, mul_sum (s := Λ), sum_mul (s := Λ)]
  rw [sum_comm, sum_comm (s := univ) (t := Λ)]
  exact congrArg (· / _) (sum_congr rfl fun x _ => hx x)

theorem sharp_iterate_adjoint (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) (k : ℕ) :
    expect μ (fun σ => f σ * (heatBathStep μ)^[k] g σ) = expect μ (fun σ => (heatBathStep μ)^[k] f σ * g σ) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sharp_step_adjoint, ih, ← Function.iterate_succ_apply]

theorem sharp_step_nonneg (hμ : ∀ σ, 0 < μ σ) {g : Config Λ → ℝ} (hg : ∀ σ, 0 ≤ g σ) (σ : Config Λ) :
    0 ≤ heatBathStep μ g σ :=
  div_nonneg (sum_nonneg fun x _ => mean_nonneg (cond_nonneg hμ {x} σ) hg) (Nat.cast_nonneg _)

theorem sharp_iterate_nonneg (hμ : ∀ σ, 0 < μ σ) {g : Config Λ → ℝ} (hg : ∀ σ, 0 ≤ g σ) (k : ℕ) (σ : Config Λ) :
    0 ≤ (heatBathStep μ)^[k] g σ := by
  induction k generalizing σ with
  | zero => exact hg σ
  | succ k ih => rw [Function.iterate_succ_apply']; exact sharp_step_nonneg hμ ih σ

/-- One step lowers the entropy by at least the mean of the single-site entropies. -/
theorem sharp_step_entropy (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) {g : Config Λ → ℝ} (hg : ∀ σ, 0 ≤ g σ) :
    entropy μ (heatBathStep μ g) ≤ entropy μ g - singleEnt μ g / Λ.card := by
  have hn := card_real_pos hne
  let φ : ℝ → ℝ := fun u => u * Real.log u
  have hj (σ : Config Λ) : φ (heatBathStep μ g σ) ≤ (Λ.card : ℝ)⁻¹ * ∑ x ∈ Λ, φ (expect (condMeasure μ {x} σ) g) := by
    have hh := Real.convexOn_mul_log.map_sum_le (t := Λ) (w := fun _ => (Λ.card : ℝ)⁻¹)
      (p := fun x => expect (condMeasure μ {x} σ) g) (fun _ _ => (inv_pos.mpr hn).le)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
      (fun x _ => mean_nonneg (cond_nonneg hμ {x} σ) hg)
    simp only [smul_eq_mul, ← mul_sum] at hh
    rw [show heatBathStep μ g σ = (Λ.card : ℝ)⁻¹ * ∑ x ∈ Λ, expect (condMeasure μ {x} σ) g by
      rw [heatBathStep, div_eq_inv_mul]]
    exact hh
  have hloc (x : Site) : expect μ (fun σ => φ (expect (condMeasure μ {x} σ) g)) =
      expect μ (fun σ => φ (g σ)) - expect μ (localEnt μ {x} g) := by
    have h0 := expect_cond hμ {x} fun σ => φ (g σ)
    rw [← h0]
    unfold expect localEnt entropy
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    unfold expect φ
    ring
  have hh := expect_mono hμ hj
  rw [expect_const_mul_sum μ _ Λ fun x σ => φ (expect (condMeasure μ {x} σ) g)] at hh
  simp only [hloc, sum_sub_distrib, sum_const, nsmul_eq_mul] at hh
  rw [mul_sub, inv_mul_cancel_left₀ hn.ne', ← div_eq_inv_mul] at hh
  unfold entropy
  rw [step_mean hμ hne]
  unfold singleEnt
  linarith

/-- The entropy decays by the factor `1 - 1 / (|Λ| A)` at every step. -/
theorem sharp_entropy_decay (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) {A : ℝ} (hA : 1 ≤ A)
    (hent : ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) → entropy μ f ≤ A * singleEnt μ f) {g : Config Λ → ℝ}
    (hg : ∀ σ, 0 ≤ g σ) {B : ℝ} (hB : entropy μ g ≤ B) (hr : 0 ≤ 1 - 1 / ((Λ.card : ℝ) * A)) (k : ℕ) :
    entropy μ ((heatBathStep μ)^[k] g) ≤ (1 - 1 / ((Λ.card : ℝ) * A)) ^ k * B := by
  have hn := card_real_pos hne
  have hA0 : 0 < A := one_pos.trans_le hA
  induction k with
  | zero => simpa using hB
  | succ k ih =>
    have hk := sharp_iterate_nonneg hμ hg k
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hr)
    refine (sharp_step_entropy hμ hne hk).trans ?_
    have h2 : entropy μ ((heatBathStep μ)^[k] g) / ((Λ.card : ℝ) * A) ≤ singleEnt μ ((heatBathStep μ)^[k] g) / Λ.card := by
      rw [div_le_div_iff₀ (mul_pos hn hA0) hn]
      nlinarith [mul_le_mul_of_nonneg_right (hent _ hk) hn.le]
    rw [sub_mul, one_mul, one_div_mul_eq_div]
    linarith

/-- The iterates of the heat-bath step converge geometrically, with the rate from the entropy. -/
theorem sharp_iterate_error (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty) {A : ℝ} (hA : 1 ≤ A)
    (hent : ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) → entropy μ f ≤ A * singleEnt μ f) {B : ℝ}
    (hmin : ∀ σ, Real.exp (-B) ≤ μ σ) (hr : 0 ≤ 1 - 1 / ((Λ.card : ℝ) * A)) {F : Config Λ → ℝ}
    (hF : ∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) (k : ℕ) (σ : Config Λ) :
    |(heatBathStep μ)^[k] F σ - expect μ F| ≤ √(B / 2) * √(1 - 1 / ((Λ.card : ℝ) * A)) ^ k := by
  let g : Config Λ → ℝ := fun τ => if τ = σ then (μ σ)⁻¹ else 0
  have hg : ∀ τ, 0 ≤ g τ := fun τ => by
    unfold g
    split_ifs
    exacts [(inv_pos.mpr (hμ σ)).le, le_rfl]
  have hdelta (H : Config Λ → ℝ) : expect μ (fun τ => g τ * H τ) = H σ := by
    unfold expect g
    rw [sum_eq_single σ (fun τ _ hτ => by simp [hτ]) (fun hh => (hh (mem_univ σ)).elim)]
    simp only [↓reduceIte]
    rw [mul_inv_cancel_left₀ (hμ σ).ne']
  have hg1 : expect μ g = 1 := by simpa using hdelta fun _ => 1
  have hB : entropy μ g ≤ B := by
    rw [entropy, hg1, hdelta fun τ => Real.log (g τ), Real.log_one, mul_zero, sub_zero]
    simp only [g, ↓reduceIte, Real.log_inv]
    have hh := Real.log_le_log (Real.exp_pos _) (hmin σ)
    rw [Real.log_exp] at hh
    linarith
  rw [← hdelta ((heatBathStep μ)^[k] F), sharp_iterate_adjoint]
  refine (sharp_pinsker (fun τ => (hμ τ).le) h1 (sharp_iterate_nonneg hμ hg k) ((iterate_mean hμ hne g k).trans hg1) hF).trans ?_
  have hd := sharp_entropy_decay hμ hne hA hent hg hB hr k
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd two_pos.le)).trans_eq ?_
  rw [mul_div_assoc, Real.sqrt_mul (pow_nonneg hr k), mul_comm]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hr k) (pow_nonneg (Real.sqrt_nonneg _) k), ← mul_pow, Real.mul_self_sqrt hr]

end Step

theorem sharp_mixing {Λ : Finset Site} (hne : Λ.Nonempty) {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) {A : ℝ}
    (hA : 1 ≤ A) (hent : ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) → entropy μ f ≤ A * singleEnt μ f) {B : ℝ}
    (hmin : ∀ σ, Real.exp (-B) ≤ μ σ) {t : ℝ} (ht : 0 ≤ t) {F : Config Λ → ℝ} (hF : ∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) (σ : Config Λ) :
    |heatBathSemigroup μ t F σ - expect μ F| ≤ √(B / 2) * Real.exp (-t / (2 * A)) := by
  have hn := card_real_pos hne
  have hn1 : (1 : ℝ) ≤ Λ.card := by exact_mod_cast hne.card_pos
  have hA0 : 0 < A := one_pos.trans_le hA
  have hnA : 0 < (Λ.card : ℝ) * A := mul_pos hn hA0
  have hr : 0 ≤ 1 - 1 / ((Λ.card : ℝ) * A) :=
    sub_nonneg.mpr ((div_le_one hnA).mpr (one_le_mul_of_one_le_of_one_le hn1 hA))
  set z := (Λ.card : ℝ) * t with hz
  have hz0 : 0 ≤ z := mul_nonneg hn.le ht
  set q := √(1 - 1 / ((Λ.card : ℝ) * A)) with hq
  let p : ℕ → ℝ := fun k => Real.exp (-z) * z ^ k / (k.factorial : ℝ)
  have hp0 (k : ℕ) : 0 ≤ p k := by positivity
  have hsum : Summable fun k => p k * (heatBathStep μ)^[k] F σ := heatBathSemigroup_summable_proof μ t F σ
  have hkey : heatBathSemigroup μ t F σ - expect μ F = ∑' k, p k * ((heatBathStep μ)^[k] F σ - expect μ F) := by
    simp_rw [mul_sub]
    rw [hsum.tsum_sub ((h7_poisson_summable z).mul_right _), tsum_mul_right, h7_poisson_tsum, one_mul]
    rfl
  have hle (k : ℕ) : ‖p k * ((heatBathStep μ)^[k] F σ - expect μ F)‖ ≤ √(B / 2) * (p k * q ^ k) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 k), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sharp_iterate_error hμ h1 hne hA hent hmin hr hF k σ) (hp0 k)
  have hb := tsum_of_norm_bounded ((h7_poisson_geom_summable z q).mul_left √(B / 2)).hasSum hle
  rw [hkey, ← Real.norm_eq_abs]
  refine hb.trans ?_
  rw [tsum_mul_left, h7_poisson_geom_tsum, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
  have hq1 : q ≤ 1 - 1 / ((Λ.card : ℝ) * A) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (1 / ((Λ.card : ℝ) * A))]
  have h3 := mul_le_mul_of_nonneg_left hq1 hz0
  have h4 : z * (1 / ((Λ.card : ℝ) * A) / 2) = t / (2 * A) := by
    rw [hz]
    field_simp
  rw [neg_div, ← h4]
  linarith

end CriticalGlauber
