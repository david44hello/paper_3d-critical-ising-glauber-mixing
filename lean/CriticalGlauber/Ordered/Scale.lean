-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Bridge

/-!
# The first excess scale (Section 5)

From the inputs on the ordered phase: the set in the definition of `N(t) = excessScale δ (β_c + t)` is not empty for small `t`, `N(t)` grows with
the tolerance, `m₊² ≤ C A_N` (Corollary 2.3 of the paper on the ordered phase), and `log N(t) / log (1 / t) → ν`.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

noncomputable section

variable {p q ν Δ : ℝ}

/-- The set in the definition of the first excess scale. -/
def excessSet (δ β : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∃ z : Site, ‖z‖ = n ∧ δ * cubeAverage n ≤ pairCorr β z - pairCorr criticalCoupling z}

theorem excessScale_eq (δ β : ℝ) : excessScale δ β = sInf (excessSet δ β) := rfl

theorem pairCorr_nonneg {β : ℝ} (hβ : 0 ≤ β) (z : Site) : 0 ≤ pairCorr β z := by
  rw [pairCorr_eq hβ]
  exact CriticalGlauber.Ising.stateCorr_nonneg hβ _

theorem cubeAverage_nonneg (r : ℕ) : 0 ≤ cubeAverage r :=
  div_nonneg (Finset.sum_nonneg fun z _ => pairCorr_nonneg criticalCoupling_nonneg z) (by positivity)

/-- The averages are positive, and comparable for `r ≤ 2 r'`. -/
theorem AverageRatioBound.average_facts (h : AverageRatioBound p q) : (∀ r : ℕ, 1 ≤ r → 0 < cubeAverage r) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r → cubeAverage r ≤ C * cubeAverage (r + 1)) ∧ Tendsto cubeAverage atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hb⟩ := h.ratio
  have hpos : ∀ r : ℕ, 1 ≤ r → 0 < cubeAverage r := fun r hr => by
    refine lt_of_le_of_ne (cubeAverage_nonneg r) fun h0 => ?_
    have h1 := (hb r r hr le_rfl).1
    rw [← h0, div_zero, div_self (by exact_mod_cast (by omega : r ≠ 0)), Real.one_rpow, mul_one] at h1
    linarith
  refine ⟨hpos, ⟨max C 1 * 2 ^ q, by positivity, fun r hr => ?_⟩, ?_⟩
  · have h1 := (hb r (r + 1) hr (by omega)).2
    have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hq : 0 ≤ q := by linarith [h.one_lt, h.lt]
    have h2 : (((r + 1 : ℕ) : ℝ) / r) ^ q ≤ 2 ^ q := by
      refine Real.rpow_le_rpow (by positivity) ?_ hq
      rw [div_le_iff₀ (by linarith)]
      push_cast
      linarith
    have h3 : C * (((r + 1 : ℕ) : ℝ) / r) ^ q ≤ max C 1 * 2 ^ q := by
      have h4 : 0 ≤ (((r + 1 : ℕ) : ℝ) / r) ^ q := by positivity
      calc _ ≤ max C 1 * (((r + 1 : ℕ) : ℝ) / r) ^ q := mul_le_mul_of_nonneg_right (le_max_left _ _) h4
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact (div_le_iff₀ (hpos (r + 1) (by omega))).mp (h1.trans h3)
  · have h1 : ∀ᶠ r : ℕ in atTop, cubeAverage r ≤ cubeAverage 1 / c * (r : ℝ) ^ (-p) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have h2 := (hb 1 r le_rfl hr).1
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      rw [Nat.cast_one, div_one, le_div_iff₀ (hpos r hr)] at h2
      have h3 : 0 < (r : ℝ) ^ p := Real.rpow_pos_of_pos hr0 p
      rw [Real.rpow_neg hr0.le, div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      linarith
    have h2 : Tendsto (fun r : ℕ => cubeAverage 1 / c * (r : ℝ) ^ (-p)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (by linarith [h.one_lt] : 0 < p)).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul (cubeAverage 1 / c)
    exact squeeze_zero' (Eventually.of_forall cubeAverage_nonneg) h1 h2

theorem magnetization_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ magnetization β :=
  Real.iInf_nonneg fun r => by rw [plusMean_eq]; exact CriticalGlauber.Ising.plusMean_nonneg hβ r

/-- For small `t` the magnetization is positive. -/
theorem OrderedEstimates.magnetization_pos (hord : OrderedEstimates ν Δ) (hν : 0 < ν * Δ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < magnetization (criticalCoupling + t) := by
  filter_upwards [hord.exponent.eventually (lt_mem_nhds hν), self_mem_nhdsWithin] with t ht ht0
  refine lt_of_le_of_ne (magnetization_nonneg (add_nonneg criticalCoupling_nonneg (le_of_lt ht0))) fun h => ?_
  rw [← h, Real.log_zero, zero_div] at ht
  exact lt_irrefl _ ht

theorem norm_axis (n : ℕ) : ‖((n : ℤ) • unitVec 0 : Site)‖ = n := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr fun i => ?_) ?_
  · by_cases h : i = 0
    · subst h
      simp [unitVec]
    · simp [unitVec, h]
  · have := norm_le_pi_norm ((n : ℤ) • unitVec 0 : Site) 0
    simpa [unitVec] using this

/-- The defining set is not empty for small `t`. -/
theorem excessSet_nonempty (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hord : OrderedEstimates ν Δ) (hν : 0 < ν * Δ)
    (δ : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (excessSet δ (criticalCoupling + t)).Nonempty := by
  obtain ⟨t₀, ht₀, hm⟩ := hord.pair
  obtain ⟨c, C, hc, hG⟩ := hpair
  filter_upwards [hord.magnetization_pos hν, self_mem_nhdsWithin, Ioo_mem_nhdsGT ht₀] with t hpos _ ht
  have hlim : Tendsto (fun n : ℕ => (C + δ) * cubeAverage n) atTop (𝓝 0) := by
    simpa using hratio.average_facts.2.2.const_mul (C + δ)
  have hev := hlim.eventually (gt_mem_nhds (pow_pos hpos 2))
  obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
  refine ⟨n, hn1, (n : ℤ) • unitVec 0, norm_axis n, ?_⟩
  have h1 := hm t ht.1 ht.2 ((n : ℤ) • unitVec 0)
  have h2 := (hG _ n hn1 (norm_axis n)).2
  linarith

/-- The scale grows with the tolerance. -/
theorem excessScale_mono {δ δ' β : ℝ} (h : δ' ≤ δ) (hne : (excessSet δ β).Nonempty) : excessScale δ' β ≤ excessScale δ β := by
  obtain ⟨h1, z, hz, h2⟩ := Nat.sInf_mem hne
  exact Nat.sInf_le ⟨h1, z, hz, (mul_le_mul_of_nonneg_right h (cubeAverage_nonneg _)).trans h2⟩

/-- `N(t) ≥ t^(-ν + α)` for every fixed tolerance and small `t`. -/
theorem excessScale_lower (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hord : OrderedEstimates ν Δ) (hν : 0 < ν * Δ)
    {δ : ℝ} (hδ : 0 < δ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ (-ν + α) ≤ (excessScale δ (criticalCoupling + t) : ℝ) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hord.scale α hα
  obtain ⟨t₀, ht₀, h2⟩ := h1 (min δ δ₁) (lt_min hδ hδ₁) (min_le_right _ _)
  filter_upwards [excessSet_nonempty hpair hratio hord hν δ, Ioo_mem_nhdsGT ht₀] with t hne ht
  exact (h2 t ht.1 ht.2).trans (by exact_mod_cast excessScale_mono (min_le_left _ _) hne)

/-- `N(t) → ∞`. -/
theorem tendsto_excessScale (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hord : OrderedEstimates ν Δ) (hν : 0 < ν)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => (excessScale δ (criticalCoupling + t) : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' _ (excessScale_lower hpair hratio hord (mul_pos hν hΔ) hδ (α := ν / 2) (by linarith)) ?_
  exact tendsto_rpow_neg_nhdsGT_zero (by linarith)

/-- Corollary 2.3 of the paper on the ordered phase: `m₊(β_c + t)² ≤ C A_N`. -/
theorem magnetization_sq_le (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hord : OrderedEstimates ν Δ) (hν : 0 < ν)
    (hΔ : 0 < Δ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      magnetization (criticalCoupling + t) ^ 2 ≤ C * cubeAverage (excessScale δ (criticalCoupling + t)) := by
  obtain ⟨t₀, ht₀, hm⟩ := hord.pair
  obtain ⟨hpos, ⟨D, hD, hstep⟩, _⟩ := hratio.average_facts
  obtain ⟨c, C, hc, hG⟩ := hpair
  refine ⟨(|C| + δ) * D, by positivity, ?_⟩
  filter_upwards [(tendsto_excessScale ⟨c, C, hc, hG⟩ hratio hord hν hΔ hδ).eventually (eventually_ge_atTop 2), Ioo_mem_nhdsGT ht₀]
    with t hN ht
  set N := excessScale δ (criticalCoupling + t) with hNdef
  have hN2 : 2 ≤ N := by exact_mod_cast hN
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnot : n ∉ excessSet δ (criticalCoupling + t) := fun h => by
    have := Nat.sInf_le h
    rw [← excessScale_eq, ← hNdef] at this
    omega
  have h1 : pairCorr (criticalCoupling + t) ((n : ℤ) • unitVec 0) - pairCorr criticalCoupling ((n : ℤ) • unitVec 0) < δ * cubeAverage n := by
    by_contra hcon
    exact hnot ⟨hn1, _, norm_axis n, not_lt.mp hcon⟩
  have h2 := hm t ht.1 ht.2 ((n : ℤ) • unitVec 0)
  have h3 := (hG _ n hn1 (norm_axis n)).2
  have h4 : C * cubeAverage n ≤ |C| * cubeAverage n := mul_le_mul_of_nonneg_right (le_abs_self C) (cubeAverage_nonneg n)
  have h5 := hstep n hn1
  rw [hn]
  calc _ ≤ (|C| + δ) * cubeAverage n := by linarith
    _ ≤ (|C| + δ) * (D * cubeAverage (n + 1)) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **The scale**: `N(t) = t^(-ν + o(1))`. -/
theorem tendsto_log_excessScale (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hdis : DisorderedExponents ν Δ)
    (hord : OrderedEstimates ν Δ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t => Real.log (excessScale δ (criticalCoupling + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 ν) := by
  have hν := hdis.pos
  have hΔ : 0 < Δ := by linarith [hdis.one_lt]
  obtain ⟨C, hC, hsq⟩ := magnetization_sq_le hpair hratio hord hν hΔ hδ
  have hNlim := tendsto_excessScale hpair hratio hord hν hΔ hδ
  have hNnat : Tendsto (fun t => excessScale δ (criticalCoupling + t)) (𝓝[>] 0) atTop := tendsto_natCast_atTop_iff.mp hNlim
  have havg := hdis.average.comp hNnat
  have hlogt : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hpos := hratio.average_facts.1
  -- the upper estimate: `(2 Δ - e) log N ≤ log C + 2 (ν Δ + e) log (1 / t)`
  have hupper : ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0 : ℝ), (2 * Δ - e) * Real.log (excessScale δ (criticalCoupling + t)) ≤
      Real.log C + 2 * (ν * Δ + e) * Real.log (1 / t) := fun e he => by
    filter_upwards [hsq, hord.magnetization_pos (mul_pos hν hΔ), hord.exponent.eventually (gt_mem_nhds (by linarith : ν * Δ < ν * Δ + e)),
      havg.eventually (gt_mem_nhds (by linarith : -(2 * Δ) < -(2 * Δ) + e)), hNlim.eventually (eventually_ge_atTop 2),
      Ioo_mem_nhdsGT one_pos] with t h1 h2 h3 h4 h5 h6
    set N := excessScale δ (criticalCoupling + t)
    have hN2 : 2 ≤ N := by exact_mod_cast h5
    have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
    have hlt : Real.log t < 0 := Real.log_neg h6.1 h6.2
    have h7 := Real.log_le_log (pow_pos h2 2) h1
    rw [Real.log_pow, Real.log_mul hC.ne' (hpos N (by omega)).ne'] at h7
    have h8 : (ν * Δ + e) * Real.log t < Real.log (magnetization (criticalCoupling + t)) := (div_lt_iff_of_neg hlt).mp h3
    have h9 : Real.log (cubeAverage N) < (-(2 * Δ) + e) * Real.log N := (div_lt_iff₀ hlogN).mp h4
    rw [one_div, Real.log_inv]
    push_cast at h7
    nlinarith
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [excessScale_lower hpair hratio hord (mul_pos hν hΔ) hδ (α := (ν - b) / 2) (by linarith), hlogt.eventually_gt_atTop 0,
      Ioo_mem_nhdsGT one_pos] with t h1 h2 h3
    rw [lt_div_iff₀ h2]
    have h4 := Real.log_le_log (Real.rpow_pos_of_pos h3.1 _) h1
    rw [Real.log_rpow h3.1] at h4
    rw [one_div, Real.log_inv] at h2 ⊢
    nlinarith
  · -- choose `e` with `2 (ν Δ + e) < b (2 Δ - e)`
    obtain ⟨e, he, he1, he2⟩ : ∃ e : ℝ, 0 < e ∧ e < 2 * Δ ∧ 2 * (ν * Δ + e) < b * (2 * Δ - e) := by
      have hb0 : 0 < b := hν.trans hb
      refine ⟨min Δ (Δ * (b - ν) / (2 + b)), lt_min hΔ (by have := sub_pos.mpr hb; positivity),
        (min_le_left _ _).trans_lt (by linarith), ?_⟩
      have h1 : min Δ (Δ * (b - ν) / (2 + b)) * (2 + b) ≤ Δ * (b - ν) := by
        rw [← le_div_iff₀ (by linarith)]
        exact min_le_right _ _
      have h2 : 0 < Δ * (b - ν) := mul_pos hΔ (sub_pos.mpr hb)
      nlinarith
    have hgap : 0 < b * (2 * Δ - e) - 2 * (ν * Δ + e) := by linarith
    filter_upwards [hupper e he, hlogt.eventually_gt_atTop (|Real.log C| / (b * (2 * Δ - e) - 2 * (ν * Δ + e))),
      hlogt.eventually_gt_atTop 0] with t h1 h2 h3
    rw [div_lt_iff₀ h3]
    have h4 := (div_lt_iff₀ hgap).mp h2
    have h5 := le_abs_self (Real.log C)
    have h6 : 0 < 2 * Δ - e := by linarith
    have h7 : (2 * Δ - e) * Real.log (excessScale δ (criticalCoupling + t)) < (2 * Δ - e) * (b * Real.log (1 / t)) := by nlinarith
    exact lt_of_mul_lt_mul_left h7 h6.le

end

end CriticalGlauber
