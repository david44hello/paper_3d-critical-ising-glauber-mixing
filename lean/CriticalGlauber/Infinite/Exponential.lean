-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The exponential of a bounded operator, applied to a vector

For a bounded operator `A` on a real Banach space `E`:

* `opExp_hasSum`: `exp (t • A) v` is the sum of the vectors `(t ^ k / k!) • A ^ k v`.
* `opExp_shift`: `exp (t • (A - c • 1)) v = e^{-c t} • exp (t • A) v`.
* `opExp_hasDerivAt`, `opExp_hasDerivAt'`: the derivative in `t`.
* `opExp_sub_le`: a bound for the difference of `exp (t • B) v` and `exp (t • A) v` when `exp (s • B)` is a contraction.
-/

@[expose] public section

namespace CriticalGlauber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isTopologicalRing_opNorm : IsTopologicalRing (E →L[ℝ] E) := inferInstance

/-- The series that bounds the exponential series of an operator which multiplies a size by at most `a`. -/
theorem hasSum_exp_bound (t a M : ℝ) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (a ^ k * M)) (Real.exp (t * a) * M) := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (t * a)).mul_right M
  rw [← Real.exp_eq_exp_ℝ] at h1
  have heq : (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (a ^ k * M)) =
      fun k : ℕ => (t * a) ^ k / (k.factorial : ℝ) * M := by
    funext k
    rw [mul_pow]
    ring
  rw [heq]
  exact h1

theorem opExp_zero (A : E →L[ℝ] E) (v : E) : NormedSpace.exp ((0 : ℝ) • A) v = v := by
  rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

variable [CompleteSpace E]

/-- The exponential series of `t • A`, applied to `v`. -/
theorem opExp_hasSum (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (A ^ k) v) (NormedSpace.exp (t • A) v) := by
  have h1 := (ContinuousLinearMap.apply ℝ E v).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))
  have heq : (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (A ^ k) v) = fun k : ℕ =>
      ContinuousLinearMap.apply ℝ E v (((k.factorial : ℝ)⁻¹) • (t • A) ^ k) := by
    funext k
    rw [smul_pow, smul_smul, ContinuousLinearMap.apply_apply, smul_apply, div_eq_inv_mul]
  rw [heq]
  exact h1

theorem opExp_add_of_commute {A B : E →L[ℝ] E} (hAB : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hAB
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

/-- The semigroup law. -/
theorem opExp_add (A : E →L[ℝ] E) (s t : ℝ) (v : E) :
    NormedSpace.exp ((s + t) • A) v = NormedSpace.exp (s • A) (NormedSpace.exp (t • A) v) := by
  rw [add_smul, opExp_add_of_commute (((Commute.refl A).smul_left s).smul_right t), mul_apply_eq_comp]

/-- A multiple of the identity in the exponent is a factor. -/
theorem opExp_shift (A : E →L[ℝ] E) (c t : ℝ) (v : E) :
    NormedSpace.exp (t • (A - c • (1 : E →L[ℝ] E))) v = Real.exp (-(c * t)) • NormedSpace.exp (t • A) v := by
  have hone : NormedSpace.exp ((-(c * t)) • (1 : E →L[ℝ] E)) = Real.exp (-(c * t)) • 1 := by
    have h1 := NormedSpace.algebraMap_exp_comm (𝔸 := E →L[ℝ] E) (-(c * t))
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] at h1
    exact h1.symm
  have hsplit : t • (A - c • (1 : E →L[ℝ] E)) = (-(c * t)) • (1 : E →L[ℝ] E) + t • A := by
    rw [smul_sub, smul_smul, mul_comm t c]
    module
  rw [hsplit, opExp_add_of_commute ((Commute.one_left (t • A)).smul_left _), hone, smul_mul_assoc, one_mul,
    smul_apply]

theorem opExp_hasDerivAt (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v) (NormedSpace.exp (t • A) (A v)) t := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at h1
  exact h1

theorem opExp_hasDerivAt' (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t := by
  have h1 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply (hasDerivAt_const t v)
  rw [map_zero, add_zero] at h1
  exact h1

/-- Two exponentials applied to `v` differ by at most `t K`, if `exp (s • B)` is a contraction for `s ≥ 0` and
`B - A` has size at most `K` on the vectors `exp (s • A) v`, `0 ≤ s ≤ t`. -/
theorem opExp_sub_le (A B : E →L[ℝ] E) (v : E) {t K : ℝ} (ht : 0 ≤ t)
    (hB : ∀ s : ℝ, 0 ≤ s → ∀ w : E, ‖NormedSpace.exp (s • B) w‖ ≤ ‖w‖)
    (hK : ∀ s : ℝ, 0 ≤ s → s ≤ t → ‖B (NormedSpace.exp (s • A) v) - A (NormedSpace.exp (s • A) v)‖ ≤ K) :
    ‖NormedSpace.exp (t • B) v - NormedSpace.exp (t • A) v‖ ≤ K * t := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp ((t - r) • B) (NormedSpace.exp (r • A) v))
      (NormedSpace.exp ((t - s) • B) (A (NormedSpace.exp (s • A) v) - B (NormedSpace.exp (s • A) v))) s := by
    intro s
    have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) B (t - s)).comp_const_sub t s).clm_apply
      (opExp_hasDerivAt' A s v)
    refine h1.congr_deriv ?_
    rw [map_sub, neg_apply, mul_apply_eq_comp, neg_add_eq_sub]
  have hbound : ∀ s ∈ Set.Ico 0 t, ‖NormedSpace.exp ((t - s) • B)
      (A (NormedSpace.exp (s • A) v) - B (NormedSpace.exp (s • A) v))‖ ≤ K := by
    intro s hs
    refine (hB _ (sub_nonneg.2 hs.2.le) _).trans ?_
    rw [norm_sub_rev]
    exact hK s hs.1 hs.2.le
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hderiv s).hasDerivWithinAt) hbound t
    (Set.right_mem_Icc.2 ht)
  rw [sub_self, opExp_zero, opExp_zero, sub_zero, norm_sub_rev] at h1
  exact h1

end CriticalGlauber
