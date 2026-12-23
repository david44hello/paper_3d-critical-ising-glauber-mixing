-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions

/-!
# The Chebyshev bound for a symmetric operator with spectrum in `[0, 1 - d]`

If `⟪U, Q ^ j V⟫ = ⟪U, V⟫` for `j ≤ k` and the spectrum of `Q` lies in `[0, 1 - d]`, then
`|⟪U, V⟫| ≤ 2 exp (-2 k √d) ‖U‖ ‖V‖`.  The proof applies the Chebyshev polynomial `T_k` of `2 Q / (1 - d) - 1`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset Polynomial

theorem gu_two_mul_le_log {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 2 * s ≤ Real.log ((1 + s) / (1 - s)) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (abs_lt.2 ⟨by linarith, h1⟩)
  have h2 := sum_le_hasSum {0} (fun i _ => by positivity) h
  rw [Real.log_div (by linarith) (by linarith)]
  simpa using h2

/-- The value of `T_k` at `(1 + d) / (1 - d) = 2 / (1 - d) - 1` is at least `exp (2 k √d) / 2`. -/
theorem gu_cheb_lower {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 1) (k : ℕ) :
    Real.exp (2 * k * √d) / 2 ≤ (Chebyshev.T ℝ (k : ℤ)).eval (2 / (1 - d) - 1) := by
  have hs0 := Real.sqrt_nonneg d
  have hs1 : √d < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using h1
  have hsq := Real.sq_sqrt h0
  have hm : 1 - √d ≠ 0 := by linarith
  have hp : 1 + √d ≠ 0 := by linarith
  have hy : 0 < (1 + √d) / (1 - √d) := div_pos (by linarith) (by linarith)
  have hc : 2 / (1 - d) - 1 = Real.cosh (Real.log ((1 + √d) / (1 - √d))) := by
    have h3 : 1 - d = (1 - √d) * (1 + √d) := by nlinarith
    rw [Real.cosh_log hy, h3]
    field_simp
    ring
  rw [hc, Chebyshev.T_real_cosh, Real.cosh_eq]
  have h4 := gu_two_mul_le_log hs0 hs1
  have h5 : Real.exp (2 * k * √d) ≤ Real.exp (((k : ℤ) : ℝ) * Real.log ((1 + √d) / (1 - √d))) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    linarith
  have h6 := Real.exp_pos (-(((k : ℤ) : ℝ) * Real.log ((1 + √d) / (1 - √d))))
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gu_cheb_bound [FiniteDimensional ℝ E] (Q : E →ₗ[ℝ] E) (hQ : Q.IsSymmetric) {d : ℝ} (h0 : 0 ≤ d) (h1 : d < 1)
    (hpos : ∀ f, 0 ≤ inner ℝ f (Q f)) (hle : ∀ f, inner ℝ f (Q f) ≤ (1 - d) * ‖f‖ ^ 2) (U V : E) (k : ℕ)
    (hinv : ∀ j ≤ k, inner ℝ U ((Q ^ j) V) = inner ℝ U V) :
    |inner ℝ U V| ≤ 2 * Real.exp (-(2 * k * √d)) * (‖U‖ * ‖V‖) := by
  set b := hQ.eigenvectorBasis rfl with hb
  set lam := hQ.eigenvalues rfl with hlamdef
  have happ : ∀ i, Q (b i) = lam i • b i := fun i => hQ.apply_eigenvectorBasis rfl i
  have hlam : ∀ i, 0 ≤ lam i ∧ lam i ≤ 1 - d := by
    intro i
    have e : inner ℝ (b i) (Q (b i)) = lam i := by
      rw [happ i, inner_smul_right, real_inner_self_eq_norm_sq, b.norm_eq_one]
      ring
    have h2 := hpos (b i)
    have h3 := hle (b i)
    rw [e] at h2 h3
    rw [b.norm_eq_one] at h3
    exact ⟨h2, by linarith⟩
  have hpow : ∀ j, inner ℝ U ((Q ^ j) V) = ∑ i, lam i ^ j * (inner ℝ U (b i) * inner ℝ (b i) V) := by
    intro j
    rw [← b.sum_inner_mul_inner U]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : inner ℝ (b i) ((Q ^ j) V) = lam i ^ j * inner ℝ (b i) V := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, ← hQ, happ i, real_inner_smul_left, ih]
        ring
    rw [e]
    ring
  have ha : (0 : ℝ) < 1 - d := by linarith
  set p : ℝ[X] := (Chebyshev.T ℝ (k : ℤ)).comp (C (2 / (1 - d)) * X - 1) with hp
  have hdeg : p.natDegree < k + 1 := by
    have h2 : (C (2 / (1 - d)) * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree
    have h3 : (Chebyshev.T ℝ (k : ℤ)).natDegree = k := by simp
    have h4 := Polynomial.natDegree_comp_le (p := Chebyshev.T ℝ (k : ℤ)) (q := C (2 / (1 - d)) * X - 1)
    rw [h3, ← hp] at h4
    have := Nat.mul_le_mul_left k h2
    omega
  have hev : ∀ t : ℝ, p.eval t = (Chebyshev.T ℝ (k : ℤ)).eval (2 / (1 - d) * t - 1) := by
    intro t
    simp [hp]
  have hbd : ∀ i, |p.eval (lam i)| ≤ 1 := by
    intro i
    obtain ⟨l0, l1⟩ := hlam i
    rw [hev]
    refine Chebyshev.abs_eval_T_real_le_one _ (abs_le.2 ⟨?_, ?_⟩)
    · have : 0 ≤ 2 / (1 - d) * lam i := by positivity
      linarith
    · have : 2 / (1 - d) * lam i ≤ 2 / (1 - d) * (1 - d) := mul_le_mul_of_nonneg_left l1 (by positivity)
      rw [div_mul_cancel₀ _ ha.ne'] at this
      linarith
  have hsum : p.eval 1 * inner ℝ U V = ∑ i, p.eval (lam i) * (inner ℝ U (b i) * inner ℝ (b i) V) := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [one_pow, mul_one, ← hinv j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), hpow j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hCS : |p.eval 1 * inner ℝ U V| ≤ ‖U‖ * ‖V‖ := by
    rw [hsum]
    calc |∑ i, p.eval (lam i) * (inner ℝ U (b i) * inner ℝ (b i) V)|
        ≤ ∑ i, |p.eval (lam i) * (inner ℝ U (b i) * inner ℝ (b i) V)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ‖inner ℝ U (b i)‖ * ‖inner ℝ (b i) V‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_of_le_one_left (by positivity) (hbd i)
      _ ≤ √(∑ i, ‖inner ℝ U (b i)‖ ^ 2) * √(∑ i, ‖inner ℝ (b i) V‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ‖U‖ * ‖V‖ := by
          rw [b.sum_sq_norm_inner_left, b.sum_sq_norm_inner_right, Real.sqrt_sq (norm_nonneg _),
            Real.sqrt_sq (norm_nonneg _)]
  have hlow := gu_cheb_lower h0 h1 k
  rw [show 2 / (1 - d) - 1 = 2 / (1 - d) * 1 - 1 by ring, ← hev] at hlow
  have hep := Real.exp_pos (2 * k * √d)
  rw [abs_mul, abs_of_pos (by linarith)] at hCS
  have h7 : Real.exp (2 * k * √d) / 2 * |inner ℝ U V| ≤ ‖U‖ * ‖V‖ :=
    (mul_le_mul_of_nonneg_right hlow (abs_nonneg _)).trans hCS
  calc |inner ℝ U V| = 2 * Real.exp (-(2 * k * √d)) * (Real.exp (2 * k * √d) / 2 * |inner ℝ U V|) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ 2 * Real.exp (-(2 * k * √d)) * (‖U‖ * ‖V‖) := mul_le_mul_of_nonneg_left h7 (by positivity)

end CriticalGlauber
