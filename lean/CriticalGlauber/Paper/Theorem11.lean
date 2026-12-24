-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Bounds

/-! # Theorem 1.1: polynomial mixing at criticality, for regions and for the periodic box -/

@[expose] public section

namespace CriticalGlauber

/-- A constant of the form `C (2 + L)^C exp C` is at most a power of `L`. -/
theorem exists_power_bound {C : ℝ} (hC : 1 ≤ C) : ∃ C' : ℝ, ∀ L : ℕ, 2 ≤ L →
    C * (2 + L : ℝ) ^ C * Real.exp C ≤ (L : ℝ) ^ C' := by
  set N := ⌈C * Real.exp C⌉₊ with hN
  refine ⟨2 * C + N, fun L hL => ?_⟩
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 : (2 + L : ℝ) ^ C ≤ (L : ℝ) ^ (2 * C) := by
    rw [Real.rpow_mul hL0.le]
    refine Real.rpow_le_rpow (by linarith) ?_ (by linarith)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast]
    push_cast
    nlinarith
  have h2 : C * Real.exp C ≤ (L : ℝ) ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    calc C * Real.exp C ≤ (N : ℝ) := Nat.le_ceil _
      _ ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ (L : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hL2 N
  rw [Real.rpow_add hL0]
  calc C * (2 + L : ℝ) ^ C * Real.exp C = (2 + L : ℝ) ^ C * (C * Real.exp C) := by ring
    _ ≤ (L : ℝ) ^ (2 * C) * (L : ℝ) ^ (N : ℝ) := by gcongr

theorem HuangDecoupling.upTo {βc : ℝ} (h : HuangDecoupling βc) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, DecouplingUpTo βc 1 1 R K := by
  obtain ⟨K, hK⟩ := h 1 1 one_pos le_rfl
  exact ⟨max K 0, le_max_right _ _, fun R Λ J g η hJ B D hB hD ℓ hℓ _ h1 h2 b e hbe =>
    (hK Λ J g η hJ B D hB hD ℓ hℓ h1 h2 b e hbe).trans (le_max_left _ _)⟩

/-- The bounds of Theorem 1.1 for couplings in `[0, β]`, from the decoupling estimate for the same number `β`. -/
theorem mixing_of_decoupling_proof {β : ℝ} (hodds : HuangDecoupling β) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J β →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J β →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) := by
  obtain ⟨K, hK, hdec⟩ := hodds.upTo
  obtain ⟨C, hC, hb⟩ := bounds_of_decoupling (max β 0) K (le_max_right _ _) hK
  obtain ⟨C', hC'⟩ := exists_power_bound hC
  refine ⟨C', fun L hL => ?_⟩
  obtain ⟨h1, h2⟩ := hb β (L + 50 : ℕ) (L + 50) (le_max_left _ _) (by omega) le_rfl (hdec _) L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpos : 0 < C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / (L + 50 : ℕ)) ^ 2) := by positivity
  have hle : C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / (L + 50 : ℕ)) ^ 2) ≤ (L : ℝ) ^ C' := by
    refine le_trans ?_ (hC' L hL)
    have hq : ((L : ℝ) / (L + 50 : ℕ)) ^ 2 ≤ 1 := by
      refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr ?_)
      push_cast
      linarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  exact ⟨fun a Λ hΛ hne J h η hJ => (h1 a Λ hΛ hne J h η hJ).mono (h4_isingMeasure_pos J h η) hpos hle,
    fun J h hJ => (h2 J h hJ).mono (torusMeasure_pos J h) hpos hle⟩

theorem thm_1_1_proof (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J criticalCoupling →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J criticalCoupling →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) :=
  mixing_of_decoupling_proof hodds

end CriticalGlauber
