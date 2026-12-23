-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Bridge
public import CriticalGlauber.Gap.Pair

/-!
# The critical pair correlation between two cubes of side `m`

The two cubes are `[0, m)³` and its translate by `3 m` in the first direction.  All distances between them lie between `2 m + 1` and
`4 m - 1`, so the pair correlation is at least a constant times `A_m`.  For `R ≥ N m` with a large fixed `N` this stays true after a
term `C A_R` is taken away.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

/-- The translation by `3 m` in the first direction. -/
def far (m : ℕ) : Site := Pi.single 0 (3 * (m : ℤ))

theorem far_zero (m : ℕ) : far m 0 = 3 * (m : ℤ) := by simp [far]

theorem far_ne {i : Fin 3} (hi : i ≠ 0) (m : ℕ) : far m i = 0 := by simp [far, hi]

theorem infinite_pair_nonneg {β : ℝ} (hβ : 0 ≤ β) (z : Site) : 0 ≤ pairCorr β z := by
  rw [pairCorr_eq hβ]
  exact CriticalGlauber.Ising.stateCorr_nonneg hβ _

theorem averages_pos {p q : ℝ} (hratio : AverageRatioBound p q) {r : ℕ} (hr : 1 ≤ r) : 0 < cubeAverage r := by
  obtain ⟨c, C, hc, h⟩ := hratio.ratio
  have h1 := (h r r hr le_rfl).1
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  rw [div_self hr0, Real.one_rpow, mul_one] at h1
  have h0 : 0 ≤ cubeAverage r := div_nonneg (sum_nonneg fun z _ => infinite_pair_nonneg criticalCoupling_nonneg z) (by positivity)
  refine lt_of_le_of_ne h0 fun h2 => ?_
  rw [← h2, div_zero] at h1
  linarith

/-- The distance between two sites of the two cubes. -/
theorem exists_norm_far {m : ℕ} {x y : Site} (hx : x ∈ torusBox m) (hy : y ∈ torusBox m) :
    ∃ n : ℕ, 2 * m + 1 ≤ n ∧ n ≤ 4 * m ∧ ‖y + far m - x‖ = n := by
  have h1 := fun i => mem_torusBox.mp hx i
  have h2 := fun i => mem_torusBox.mp hy i
  have e0 : (y + far m - x) 0 = y 0 + 3 * m - x 0 := by simp [far_zero]
  have e1 : ∀ i, i ≠ 0 → (y + far m - x) i = y i - x i := fun i hi => by simp [far_ne hi]
  have h10 := h1 0
  have h20 := h2 0
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = y 0 + 3 * m - x 0 := ⟨(y 0 + 3 * m - x 0).toNat, Int.toNat_of_nonneg (by omega)⟩
  refine ⟨n, by omega, by omega, le_antisymm ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Int.norm_eq_abs, ← Int.cast_natCast (R := ℝ) n, ← Int.cast_abs]
    refine Int.cast_le.mpr (abs_le.mpr ?_)
    by_cases hi : i = 0
    · subst hi
      rw [e0]
      omega
    · have h3 := h1 i
      have h4 := h2 i
      rw [e1 i hi]
      omega
  · have h3 := norm_le_pi_norm (y + far m - x) 0
    rw [e0, ← hn, Int.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity)] at h3
    exact h3

theorem exists_scale_bounds {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (C₃ : ℝ) :
    ∃ (c₀ : ℝ) (N : ℕ), 0 < c₀ ∧ 8 ≤ N ∧ ∀ m R : ℕ, 1 ≤ m → N * m ≤ R → ∀ x ∈ torusBox m, ∀ y ∈ torusBox m,
      c₀ * cubeAverage m ≤ pairCorr criticalCoupling (y + far m - x) - C₃ * cubeAverage R := by
  obtain ⟨c₁, C₁, hc₁, hG⟩ := hpair
  obtain ⟨c₂, C₂, hc₂, hr⟩ := hratio.ratio
  have hA : ∀ r : ℕ, 1 ≤ r → 0 < cubeAverage r := fun r => averages_pos hratio
  have hC₂ : 0 < C₂ := by
    have h1 := hr 1 1 le_rfl le_rfl
    simp only [Nat.cast_one, div_one, Real.one_rpow, mul_one] at h1
    linarith [h1.1, h1.2]
  set D := max C₃ 1 with hD
  have hD0 : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (32 * C₂ * D / (c₁ * c₂))
  refine ⟨c₁ / (32 * C₂), max N₀ 8, by positivity, le_max_right _ _, fun m R hm hR x hx y hy => ?_⟩
  set N := max N₀ 8 with hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hN8 : 8 ≤ N := le_max_right _ _
  have hNR : (N : ℝ) * m ≤ R := by exact_mod_cast hR
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 32 * C₂ * D / (c₁ * c₂) ≤ N := hN₀.trans (by exact_mod_cast le_max_left N₀ 8)
  have hmR : m ≤ R := le_trans (Nat.le_mul_of_pos_left m (by omega)) hR
  have hR1 : 1 ≤ R := hm.trans hmR
  obtain ⟨n, hn1, hn2, hn⟩ := exists_norm_far hx hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  -- the correlation
  have h1 := (hG _ n (by omega) hn).1
  have h2 : cubeAverage m ≤ 16 * C₂ * cubeAverage n := by
    have h3 := (hr m n hm (by omega)).2
    have h4 : ((n : ℝ) / m) ^ q ≤ 16 := by
      have h5 : (n : ℝ) / m ≤ 4 := by
        rw [div_le_iff₀ hm0]
        exact_mod_cast hn2
      have hq : 0 ≤ q := by linarith [hratio.one_lt, hratio.lt]
      refine (Real.rpow_le_rpow (by positivity) h5 hq).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [hratio.lt_three_halves] : q ≤ (2 : ℕ))).trans ?_
      rw [Real.rpow_natCast]
      norm_num
    rw [div_le_iff₀ (hA n (by omega))] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hA n (by omega)).le)
    nlinarith
  -- the error
  have h6 : cubeAverage R ≤ cubeAverage m / (c₂ * N) := by
    have h3 := (hr m R hm hmR).1
    have h4 : (N : ℝ) ≤ ((R : ℝ) / m) ^ p := by
      have h5 : (N : ℝ) ≤ (R : ℝ) / m := by rwa [le_div_iff₀ hm0]
      have h7 : (1 : ℝ) ≤ (R : ℝ) / m := le_trans (by exact_mod_cast (by omega : 1 ≤ N)) h5
      refine h5.trans ?_
      conv_lhs => rw [← Real.rpow_one ((R : ℝ) / m)]
      exact Real.rpow_le_rpow_of_exponent_le h7 hratio.one_lt.le
    rw [le_div_iff₀ (hA R hR1)] at h3
    rw [le_div_iff₀ (by positivity)]
    have h8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hc₂.le) (hA R hR1).le
    linarith
  have h9 : C₃ * cubeAverage R ≤ c₁ / (32 * C₂) * cubeAverage m := by
    refine (mul_le_mul_of_nonneg_right (le_max_left C₃ 1) (hA R hR1).le).trans ?_
    refine (mul_le_mul_of_nonneg_left h6 hD0.le).trans ?_
    rw [div_le_iff₀ (by positivity)] at hN1
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 := mul_le_mul_of_nonneg_right hN1 (hA m hm).le
    linarith
  have h11 : c₁ / (16 * C₂) * cubeAverage m ≤ c₁ * cubeAverage n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 hc₁.le
    linarith
  have h12 : c₁ / (16 * C₂) * cubeAverage m = 2 * (c₁ / (32 * C₂) * cubeAverage m) := by
    field_simp
    ring
  linarith

/-- The second moment of the sum of the spins in a cube, from an upper bound by the infinite correlation. -/
theorem second_moment_le {Λ : Finset Site} {μ : Config Λ → ℝ} {m : ℕ} (hm : 1 ≤ m) (w : Site)
    (h : ∀ x ∈ torusBox m, ∀ y ∈ torusBox m,
      (expect μ fun σ => siteSpin (x + w) σ * siteSpin (y + w) σ) ≤ pairCorr criticalCoupling (y + w - (x + w))) :
    (expect μ fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤ cubeAverage m * (m : ℝ) ^ 6 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [sq]
  rw [expect_sum_mul_sum _ _ (fun x => siteSpin (x + w)) fun y => siteSpin (y + w)]
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => h x hx y hy).trans ?_
  refine (sum_box_le (fun z => infinite_pair_nonneg criticalCoupling_nonneg z) m w).trans (le_of_eq ?_)
  unfold cubeAverage
  field_simp

end CriticalGlauber
