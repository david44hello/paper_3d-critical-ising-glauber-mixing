-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Ordered.Scale
public import CriticalGlauber.Paper.Theorem11

/-! # Theorem 5.1: the ordered side, and the window of polynomial mixing -/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

variable {p q ν Δ : ℝ}

theorem DecouplingUpTo.mono {β c₁ C₁ M K K' : ℝ} (h : DecouplingUpTo β c₁ C₁ M K) (hK : K ≤ K') : DecouplingUpTo β c₁ C₁ M K' :=
  fun Λ J g η hJ B D hB hD ℓ hℓ hM h1 h2 b e hbe => (h Λ J g η hJ B D hB hD ℓ hℓ hM h1 h2 b e hbe).trans hK

/-- Theorem 5.1 with `1 ≤ C`. -/
theorem thm_5_1_core (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C δ₀ : ℝ, 1 ≤ C ∧ 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → 1 ≤ excessScale δ (criticalCoupling + t) ∧
        ∀ L : ℕ, 2 ≤ L →
          (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
            ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
              MixingBounds (isingMeasure Λ J h η)
                (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
          ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
            MixingBounds (torusMeasure L J h)
              (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
      Tendsto (fun t => Real.log (excessScale δ (criticalCoupling + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 ν) := by
  have hν := hdis.pos
  have hΔ : 0 < Δ := by linarith [hdis.one_lt]
  obtain ⟨δ₀, c, K, hδ₀, hc, hodds⟩ := hord.odds
  obtain ⟨C, hC, hb⟩ := bounds_of_decoupling (criticalCoupling + 1) (max (K 1 1) 0)
    (by linarith [criticalCoupling_nonneg]) (le_max_right _ _)
  set C' := C * (1 + 4 / c ^ 2) with hC'
  have hcc : 0 ≤ 4 / c ^ 2 := by positivity
  have hCC' : C ≤ C' := le_mul_of_one_le_right (by linarith) (by linarith)
  refine ⟨C', δ₀, hC.trans hCC', hδ₀, fun δ hδ hδ' => ⟨?_, tendsto_log_excessScale hpair hratio hdis hord hδ⟩⟩
  obtain ⟨t₁, ht₁, hdec⟩ := hodds δ hδ hδ'
  have hev := ((tendsto_excessScale hpair hratio hord hν hΔ hδ).eventually (eventually_ge_atTop (51 / c))).and (Ioo_mem_nhdsGT one_pos)
  obtain ⟨t₂, ht₂, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, fun t ht htlt => ?_⟩
  obtain ⟨hN, ht1⟩ := hev ⟨ht, htlt.trans_le (min_le_right _ _)⟩
  set N := excessScale δ (criticalCoupling + t) with hNdef
  have hcN : 51 ≤ c * N := by
    have := (div_le_iff₀ hc).mp hN
    linarith
  have hN0 : (0 : ℝ) < N := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.mp h)
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  refine ⟨hN1, fun L hL => ?_⟩
  set M := ⌊c * N⌋₊ with hM
  have hMle : (M : ℝ) ≤ c * N := Nat.floor_le (by linarith)
  have hMlt : c * N < M + 1 := Nat.lt_floor_add_one _
  have hM50 : 50 ≤ M := Nat.le_floor (by push_cast; linarith)
  obtain ⟨h1, h2⟩ := hb (criticalCoupling + t) (c * N) M (by linarith [ht1.2]) hM50 hMle
    ((hdec t ht (htlt.trans_le (min_le_left _ _)) 1 1 one_pos le_rfl).mono (le_max_left _ _)) L hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpos : 0 < C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2) := by positivity
  have hle : C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2) ≤
      C' * (2 + L : ℝ) ^ C' * Real.exp (C' * ((L : ℝ) / N) ^ 2) := by
    have hMhalf : c * N / 2 ≤ M := by linarith
    have hq : ((L : ℝ) / M) ^ 2 ≤ 4 / c ^ 2 * ((L : ℝ) / N) ^ 2 := by
      have h3 : (L : ℝ) / M ≤ L / (c * N / 2) := div_le_div_of_nonneg_left hL0.le (by positivity) hMhalf
      calc ((L : ℝ) / M) ^ 2 ≤ (L / (c * N / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = _ := by field_simp; ring
    have he : C * ((L : ℝ) / M) ^ 2 ≤ C' * ((L : ℝ) / N) ^ 2 := by
      have h3 : 0 ≤ ((L : ℝ) / N) ^ 2 := by positivity
      calc _ ≤ C * (4 / c ^ 2 * ((L : ℝ) / N) ^ 2) := mul_le_mul_of_nonneg_left hq (by linarith)
        _ ≤ C * ((1 + 4 / c ^ 2) * ((L : ℝ) / N) ^ 2) := by gcongr; linarith
        _ = _ := by rw [hC']; ring
    have hp : (2 + L : ℝ) ^ C ≤ (2 + L : ℝ) ^ C' := Real.rpow_le_rpow_of_exponent_le (by linarith) hCC'
    have hC'0 : 0 ≤ C' := by linarith
    exact mul_le_mul (mul_le_mul hCC' hp (by positivity) hC'0) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  exact ⟨fun a Λ hΛ hne J h η hJ => (h1 a Λ hΛ hne J h η hJ).mono (h4_isingMeasure_pos J h η) hpos hle,
    fun J h hJ => (h2 J h hJ).mono (torusMeasure_pos J h) hpos hle⟩

theorem thm_5_1_proof (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → 1 ≤ excessScale δ (criticalCoupling + t) ∧
        ∀ L : ℕ, 2 ≤ L →
          (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
            ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
              MixingBounds (isingMeasure Λ J h η)
                (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
          ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
            MixingBounds (torusMeasure L J h)
              (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
      Tendsto (fun t => Real.log (excessScale δ (criticalCoupling + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 ν) := by
  obtain ⟨C, δ₀, _, h⟩ := thm_5_1_core hpair hratio hdis hord
  exact ⟨C, δ₀, h⟩

theorem thm_5_1_window_proof (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 < t → t ≤ (L : ℝ) ^ (-(1 / ν) - ε) →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) := by
  have hν := hdis.pos
  have hΔ : 0 < Δ := by linarith [hdis.one_lt]
  obtain ⟨C₁, δ, hC₁, hδ, hmain⟩ := thm_5_1_core hpair hratio hdis hord
  obtain ⟨⟨t₁, ht₁, hb⟩, _⟩ := hmain δ hδ le_rfl
  obtain ⟨C', hC'⟩ := exists_power_bound (le_max_right C₁ 1)
  refine ⟨C', fun ε hε => ?_⟩
  -- the choice of the loss in the exponent
  set s := 1 / ν + ε with hs
  have hs0 : 0 < s := by positivity
  set α := ε * ν / s with hα
  have hα0 : 0 < α := by positivity
  have hαν : s * (ν - α) = 1 := by rw [hα, hs]; field_simp; ring
  obtain ⟨t₂, ht₂, hlow⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (excessScale_lower hpair hratio hord (mul_pos hν hΔ) hδ hα0)
  have hlim : Tendsto (fun L : ℕ => (L : ℝ) ^ (-s)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hs0).comp tendsto_natCast_atTop_atTop
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (lt_min ht₁ ht₂)))
  refine ⟨max L₀ 2, fun L hL t ht htL => ?_⟩
  have hL2 : 2 ≤ L := (le_max_right _ _).trans hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have htL' : t ≤ (L : ℝ) ^ (-s) := by rwa [hs, neg_add']
  have htlt := htL'.trans_lt (hL₀ L ((le_max_left _ _).trans hL))
  obtain ⟨hN1, hb⟩ := hb t ht (htlt.trans_le (min_le_left _ _))
  obtain ⟨h1, h2⟩ := hb L hL2
  set N := excessScale δ (criticalCoupling + t) with hN
  have hLN : (L : ℝ) ≤ N := by
    refine le_trans ?_ (hlow ⟨ht, htlt.trans_le (min_le_right _ _)⟩)
    have h3 : 0 < ν - α := by
      by_contra h
      have := mul_nonpos_of_nonneg_of_nonpos hs0.le (not_lt.mp h)
      linarith
    calc (L : ℝ) = ((L : ℝ) ^ (-s)) ^ (-ν + α) := by
          rw [← Real.rpow_mul hL0.le, show -s * (-ν + α) = 1 by linarith, Real.rpow_one]
      _ ≤ t ^ (-ν + α) := Real.rpow_le_rpow_of_nonpos ht htL' (by linarith)
  have hN0 : (0 : ℝ) < N := hL0.trans_le hLN
  set C₂ := max C₁ 1
  have hC₂ : 1 ≤ C₂ := le_max_right _ _
  have hpos₁ : 0 < C₁ * (2 + L : ℝ) ^ C₁ * Real.exp (C₁ * ((L : ℝ) / N) ^ 2) := by positivity
  have hle : C₁ * (2 + L : ℝ) ^ C₁ * Real.exp (C₁ * ((L : ℝ) / N) ^ 2) ≤ (L : ℝ) ^ C' := by
    refine le_trans ?_ (hC' L hL2)
    have hC₁₂ : C₁ ≤ C₂ := le_max_left _ _
    have hq0 : 0 ≤ ((L : ℝ) / N) ^ 2 := by positivity
    have hq : ((L : ℝ) / N) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hN0).mpr hLN)
    have he : C₁ * ((L : ℝ) / N) ^ 2 ≤ C₂ := by
      calc _ ≤ C₂ * ((L : ℝ) / N) ^ 2 := mul_le_mul_of_nonneg_right hC₁₂ hq0
        _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left hq (by linarith)
        _ = C₂ := mul_one _
    have hp : (2 + L : ℝ) ^ C₁ ≤ (2 + L : ℝ) ^ C₂ := Real.rpow_le_rpow_of_exponent_le (by linarith) hC₁₂
    exact mul_le_mul (mul_le_mul hC₁₂ hp (by positivity) (by linarith)) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
  exact ⟨fun a Λ hΛ hne J h η hJ => (h1 a Λ hΛ hne J h η hJ).mono (h4_isingMeasure_pos J h η) hpos₁ hle,
    fun J h hJ => (h2 J h hJ).mono (torusMeasure_pos J h) hpos₁ hle⟩

end CriticalGlauber
