-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Discrete
public import CriticalGlauber.Proofs.Rare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! # A warm start uniform in the fields

After `m` steps the expected number of rare spins is at most the sum
of a geometric transient and a term controlled by the rarity threshold.
Apply this bound to the error function of the remaining steps. -/

variable {μ : Config Λ → ℝ} {f : Config Λ → ℝ} {K : ℝ}

theorem warm_resample (hμ : ∀ σ, 0 < μ σ) (hd : RevealBound μ K) (r a c b : ℝ)
    (hb : 0 ≤ b) (hf : ∀ τ, |f τ - a| ≤ c + b * rareCount μ r τ)
    (σ : Config Λ) (x : Site) (hx : x ∈ Λ) :
    |expect (condMeasure μ {x} σ) f - a| ≤
      c + b * (rareCount μ r σ - rareAt μ r x σ + 2 * Real.exp (K - r)) := by
  let ν := condMeasure μ {x} σ
  have h1 : ∑ τ, ν τ = 1 := h2_sum_condMeasure μ hμ _ _
  have hc : expect ν (fun τ => c + b * rareCount μ r τ) = c + b * expect ν (rareCount μ r) := by
    simp only [expect, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul,
      mul_left_comm b, mul_sum]
  have he : expect ν f - a = ∑ τ, ν τ * (f τ - a) := by
    simp only [expect, mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ expect ν (fun τ => c + b * rareCount μ r τ) := by
      refine sum_le_sum fun τ _ => ?_
      have hn : 0 ≤ ν τ := cond_nonneg hμ {x} σ τ
      rw [abs_mul, abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hf τ) hn
    _ ≤ _ := by
      rw [hc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (rareCount_resample hμ hd r x hx σ) hb) c

theorem warm_step (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) (hd : RevealBound μ K)
    (r a c b : ℝ) (hb : 0 ≤ b) (hf : ∀ τ, |f τ - a| ≤ c + b * rareCount μ r τ)
    (σ : Config Λ) :
    |heatBathStep μ f σ - a| ≤ c + b * (2 * Real.exp (K-r)) +
      (b * (1 - 1 / Λ.card)) * rareCount μ r σ := by
  have hn := card_real_pos hne
  have he : heatBathStep μ f σ - a =
      (∑ x ∈ Λ, (expect (condMeasure μ {x} σ) f - a)) / Λ.card := by
    rw [heatBathStep, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hn.ne']
  rw [he, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun x hx => warm_resample hμ hd r a c b hb hf σ x hx)).trans_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  change (Λ.card : ℝ) * c + b * ((Λ.card : ℝ) * rareCount μ r σ - rareCount μ r σ +
    (Λ.card : ℝ) * (2 * Real.exp (K-r))) = _
  field_simp
  ring

theorem warm_iterate (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) (hd : RevealBound μ K)
    (r a c : ℝ) (hf : ∀ τ, |f τ - a| ≤ c + rareCount μ r τ)
    (k : ℕ) (σ : Config Λ) :
    let q := 1 - 1 / (Λ.card : ℝ)
    |(heatBathStep μ)^[k] f σ - a| ≤ c + (1 - q^k) * Λ.card * (2 * Real.exp (K - r)) +
      q^k * rareCount μ r σ := by
  let q := 1 - 1 / (Λ.card : ℝ)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one (card_real_pos hne)).mpr
    (by exact_mod_cast card_pos.mpr hne))
  induction k generalizing σ with
  | zero => simpa using hf σ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (warm_step hμ hne hd r a _ (q ^ k) (pow_nonneg hq _) ih σ).trans_eq ?_
    change _ = c + (1 - q^(k+1)) * Λ.card * (2 * Real.exp (K - r)) +
      q^(k+1) * rareCount μ r σ
    rw [pow_succ]
    have hn := card_real_pos hne
    unfold q
    field_simp
    ring

theorem warm_bound (hμ : ∀ σ, 0 < μ σ) (hne : Λ.Nonempty) (hd : RevealBound μ K)
    (a : ℝ) (hf : ∀ τ, |f τ - a| ≤ 1 / 16 + rareCount μ (K + Λ.card + 64) τ)
    (σ : Config Λ) :
    |(heatBathStep μ)^[Λ.card * (Λ.card + 64)] f σ - a| ≤ 1 / 8 := by
  let n := (Λ.card : ℝ)
  let m := Λ.card * (Λ.card + 64)
  let r := K + n + 64
  let q := 1 - 1 / n
  have hn : 0 < n := card_real_pos hne
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hn).mpr
    (by unfold n; exact_mod_cast card_pos.mpr hne))
  have hqpow : q ^ m ≤ Real.exp (-(n + 64)) := by
    have he : q ≤ Real.exp (-(1/n)) := by
      unfold q
      linarith [Real.add_one_le_exp (-(1/n))]
    refine (pow_le_pow_left₀ hq he m).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    have hm : (m : ℝ) = n * (n + 64) := by unfold m n; push_cast; rfl
    rw [hm]
    field_simp
  have htail : n * Real.exp (-(n + 64)) ≤ 1 / 65 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 65),
      Real.exp_add]
    have ha : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
    have hb : 65 ≤ Real.exp 64 := by linarith [Real.add_one_le_exp 64]
    rw [one_mul]
    exact mul_le_mul ha hb (by norm_num) (Real.exp_pos _).le
  have hc := (rareCount_bounds μ r σ).2
  have hq0 := pow_nonneg hq m
  have hh : q^m * rareCount μ r σ ≤ 1 / 65 :=
    (mul_le_mul hqpow hc (rareCount_bounds μ r σ).1 (Real.exp_pos _).le).trans
      ((mul_comm _ n).le.trans htail)
  have hd' : (1 - q^m) * n * (2 * Real.exp (K-r)) ≤ 2 * (1/65) := by
    rw [show K-r = -(n+64) by unfold r; ring]
    have h0 : (1 - q^m) * n ≤ n := mul_le_of_le_one_left hn.le (by linarith)
    refine (mul_le_mul_of_nonneg_right h0 (by positivity : 0 ≤ 2 * Real.exp (-(n+64)))).trans ?_
    linarith
  refine (warm_iterate hμ hne hd r a (1/16) hf m σ).trans ?_
  change 1 / 16 + (1 - q^m) * n * (2 * Real.exp (K-r)) + q^m * rareCount μ r σ ≤ 1 / 8
  linarith


/-- On any configuration of sufficient mass, the variance estimate
controls pointwise error. -/
theorem step_good (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty)
    {A : ℝ} (hA : 0 < A) (hp : ∀ g, variance μ g ≤ A * dirichletForm μ g)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (k : ℕ) (σ : Config Λ) (B : ℝ)
    (hb : Real.exp (-B) ≤ μ σ) (hk : Λ.card * A * (B + 512) ≤ k) :
    |(heatBathStep μ)^[k] f σ - expect μ f| ≤ 1 / 16 := by
  let g := (heatBathStep μ)^[k] f
  have hv : μ σ * (g σ - expect μ f)^2 ≤ variance μ g := by
    rw [← iterate_mean hμ hne f k]
    exact single_le_sum (f := fun τ => μ τ * (g τ - expect μ g)^2)
      (fun τ _ => mul_nonneg (hμ τ).le (sq_nonneg _)) (mem_univ _)
  have hex : Real.exp (-(k : ℝ) / (Λ.card * A)) ≤ Real.exp (-B) * Real.exp (-512) := by
    rw [← Real.exp_add, Real.exp_le_exp, div_le_iff₀ (mul_pos (card_real_pos hne) hA)]
    linarith
  have hsmall : Real.exp (-512) ≤ ((1 : ℝ) / 16)^2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 512]
  have hs := (hv.trans (variance_decay hμ h1 hne hA hp hf k)).trans
    (hex.trans (mul_le_mul hb hsmall (Real.exp_pos _).le (hμ σ).le))
  have hs' := le_of_mul_le_mul_left hs (hμ σ)
  simpa using (sq_le_sq.mp hs')

/-- Uniform discrete-time mixing from the two static estimates. -/
theorem discrete_mixing (hμ : ∀ σ, 0 < μ σ) (h1 : ∑ σ, μ σ = 1) (hne : Λ.Nonempty)
    (hd : RevealBound μ K) (hK : 0 ≤ K)
    {A : ℝ} (hA : 0 < A) (hp : ∀ g, variance μ g ≤ A * dirichletForm μ g)
    (hf : ∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) (k : ℕ)
    (hk : (Λ.card : ℝ) * (Λ.card + 64) +
      Λ.card * A * ((2*K + Λ.card + 64) * Λ.card + 512) ≤ k) (σ : Config Λ) :
    |(heatBathStep μ)^[k] f σ - expect μ f| ≤ 1 / 8 := by
  let n := (Λ.card : ℝ)
  let m := Λ.card * (Λ.card + 64)
  let r := K + n + 64
  let B := (2 * K + n + 64) * n
  have hm : (m : ℝ) = n * (n + 64) := by unfold m n; push_cast; rfl
  have hmk : (m : ℝ) + n * A * (B + 512) ≤ k := by rw [hm]; exact hk
  have hle : m ≤ k := by
    have hz : 0 ≤ n * A * (B + 512) := by unfold B n; positivity
    exact_mod_cast (le_trans (le_add_of_nonneg_right hz) hmk)
  let j := k - m
  have hj : n * A * (B + 512) ≤ (j : ℝ) := by
    rw [show j = k - m from rfl, Nat.cast_sub hle]
    linarith
  have he (τ : Config Λ) :
      |(heatBathStep μ)^[j] f τ - expect μ f| ≤ 1 / 16 + rareCount μ r τ := by
    rcases rareCount_or_good μ r τ with hh | hh
    · exact (unit_error hμ h1 hne hf j τ).trans (by linarith)
    · have hb : Real.exp (-B) ≤ μ τ := by
        have heq : B = (K+r) * Λ.card := by unfold B r n; ring
        rw [heq]
        exact atom_lower hμ h1 hd τ r hh
      exact (step_good hμ h1 hne hA hp hf j τ B hb hj).trans
        (le_add_of_nonneg_right (rareCount_bounds μ r τ).1)
  rw [show k = m + j from (Nat.add_sub_of_le hle).symm, Function.iterate_add_apply]
  exact warm_bound hμ hne hd _ he σ

end

end CriticalGlauber
