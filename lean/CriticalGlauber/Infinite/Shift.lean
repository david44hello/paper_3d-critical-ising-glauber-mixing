-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.PlusAt

/-! # Translations of the dynamics, the least probability in a cube, and the choice of the scale -/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

/-! ### Translations -/

/-- The configuration `ξ`, seen from the site `a`. -/
def shiftConfig (a : Site) (ξ : Site → Bool) : Site → Bool := fun y => ξ (y + a)

theorem continuous_shiftConfig (a : Site) : Continuous (shiftConfig a) := continuous_pi fun y => continuous_apply (y + a)

/-- The function `F`, moved by `a`. -/
def shiftObs (a : Site) (F : Observable) : Observable := F.comp ⟨shiftConfig a, continuous_shiftConfig a⟩

theorem shiftObs_apply (a : Site) (F : Observable) (ξ : Site → Bool) : shiftObs a F ξ = F (shiftConfig a ξ) := rfl

theorem plusProb_shift (β : ℝ) (a x : Site) (ξ : Site → Bool) : plusProb β (x + a) ξ = plusProb β x (shiftConfig a ξ) := by
  have h : neighbourSum (x + a) ξ = neighbourSum x (shiftConfig a ξ) := by
    unfold neighbourSum shiftConfig
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_right_comm x a, add_sub_right_comm x a]
  unfold plusProb
  rw [h]

theorem shiftConfig_update (a x : Site) (ξ : Site → Bool) (b : Bool) :
    shiftConfig a (Function.update ξ (x + a) b) = Function.update (shiftConfig a ξ) x b := by
  funext y
  unfold shiftConfig
  by_cases hy : y = x
  · subst hy
    simp
  · rw [Function.update_of_ne hy, Function.update_of_ne fun h => hy (add_right_cancel h)]

theorem siteOp_shift (β : ℝ) (a x : Site) (F : Observable) : siteOp β (x + a) (shiftObs a F) = shiftObs a (siteOp β x F) := by
  ext ξ
  rw [shiftObs_apply, siteOp_apply, siteOp_apply, shiftObs_apply, shiftObs_apply, plusProb_shift, shiftConfig_update, shiftConfig_update]

theorem siteSum_shift (β : ℝ) (a : Site) (Λ : Finset Site) (F : Observable) :
    siteSum β (Λ.map (addRightEmbedding a)) (shiftObs a F) = shiftObs a (siteSum β Λ F) := by
  rw [siteSum_apply, siteSum_apply, Finset.sum_map]
  ext ξ
  rw [shiftObs_apply, ContinuousMap.sum_apply, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [addRightEmbedding_apply, siteOp_shift, shiftObs_apply]

theorem siteSum_pow_shift (β : ℝ) (a : Site) (Λ : Finset Site) (k : ℕ) (F : Observable) :
    (siteSum β (Λ.map (addRightEmbedding a)) ^ k) (shiftObs a F) = shiftObs a ((siteSum β Λ ^ k) F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, siteSum_shift, ih]

theorem evolution_shift (β : ℝ) (a : Site) (Λ : Finset Site) (t : ℝ) (F : Observable) :
    evolution β (Λ.map (addRightEmbedding a)) t (shiftObs a F) = shiftObs a (evolution β Λ t F) := by
  ext ξ
  rw [shiftObs_apply, evolution_apply, evolution_apply, Finset.card_map, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  congr 1
  have h1 := (ContinuousMap.evalCLM ℝ ξ).hasSum (opExp_hasSum (siteSum β (Λ.map (addRightEmbedding a))) t (shiftObs a F))
  have h2 := (ContinuousMap.evalCLM ℝ (shiftConfig a ξ)).hasSum (opExp_hasSum (siteSum β Λ) t F)
  have h3 : (fun k : ℕ => (ContinuousMap.evalCLM ℝ ξ) ((t ^ k / (k.factorial : ℝ)) •
      (siteSum β (Λ.map (addRightEmbedding a)) ^ k) (shiftObs a F))) =
      fun k : ℕ => (ContinuousMap.evalCLM ℝ (shiftConfig a ξ)) ((t ^ k / (k.factorial : ℝ)) • (siteSum β Λ ^ k) F) := funext fun k => by
    rw [siteSum_pow_shift]
    rfl
  rw [h3] at h1
  exact h1.unique h2

theorem shiftObs_plusAt (x : Site) : shiftObs x (plusAt 0) = plusAt x := by
  ext ξ
  rw [shiftObs_apply, plusAt_apply, plusAt_apply, shiftConfig, zero_add]

theorem dependsOn_plusAt (x : Site) : _root_.DependsOn (plusAt x : (Site → Bool) → ℝ) (({x} : Finset Site) : Set Site) := fun ξ ζ h => by
  rw [plusAt_apply, plusAt_apply, h x (by simp)]

/-- From a constant initial configuration all sites have the same law. -/
theorem limitEvolution_plusAt_const (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Site) (b : Bool) :
    limitEvolution β t (plusAt x) (fun _ => b) = limitEvolution β t (plusAt 0) fun _ => b := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ i, |x i| ≤ k :=
    ⟨(Finset.univ.sup fun i => (x i).natAbs), fun i => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)⟩
  set M := oscSum {x} (plusAt x) with hM
  have hosc : OscBound (plusAt x) M := oscBound_of_dependsOn (dependsOn_plusAt x)
  set K := Real.exp (6 * Real.exp 1 * t) * M * t with hK
  have hev : ∀ (Λ : Finset Site) (F G : Observable) (ξ : Site → Bool), |F ξ - G ξ| ≤ ‖F - G‖ := fun _ F G ξ =>
    ContinuousMap.norm_coe_le_norm (F - G) ξ
  -- the evolution in the shifted cube
  have hshift : ∀ n : ℕ, evolution β ((cube n).map (addRightEmbedding x)) t (plusAt x) (fun _ => b) =
      evolution β (cube n) t (plusAt 0) fun _ => b := fun n => by
    have h := congrArg (fun F : Observable => F fun _ => b) (evolution_shift β x (cube n) t (plusAt 0))
    rw [shiftObs_plusAt] at h
    exact h
  have hclose : ∀ n : ℕ, |evolution β (cube (n + k)) t (plusAt x) (fun _ => b) - evolution β (cube (n + k)) t (plusAt 0) fun _ => b| ≤
      Real.exp (-n) * K + Real.exp (-n) * K := fun n => by
    have hmem : ∀ {m : ℕ} {y : Site}, y ∈ cube m ↔ ∀ i, -(m : ℤ) ≤ y i ∧ y i ≤ m := fun {m y} => by simp [cube, Fintype.mem_piFinset]
    have hsub : cube n ⊆ (cube (n + k)).map (addRightEmbedding x) := fun y hy => by
      refine Finset.mem_map.mpr ⟨y - x, hmem.mpr fun i => ?_, by simp⟩
      have h1 := hmem.mp hy i
      have h2 := abs_le.mp (hk i)
      rw [Pi.sub_apply]
      push_cast
      constructor <;> omega
    have h1 := norm_evolution_sub_le β (n := n) subset_rfl (cube_subset_cube (Nat.le_add_right n k)) hosc ht
    have h2 := norm_evolution_sub_le β (n := n) subset_rfl hsub hosc ht
    have h3 := (hev (cube n) _ _ fun _ => b).trans h1
    have h4 := (hev (cube n) _ _ fun _ => b).trans h2
    rw [hshift] at h4
    rw [mul_assoc, ← hK] at h3 h4
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hat : ∀ y : Site, Tendsto (fun n : ℕ => evolution β (cube (n + k)) t (plusAt y) fun _ => b) atTop
      (𝓝 (limitEvolution β t (plusAt y) fun _ => b)) := fun y =>
    (((ContinuousMap.evalCLM ℝ fun _ => b).continuous.tendsto _).comp (tendsto_evolution β ht (plusAt y))).comp (tendsto_add_atTop_nat k)
  have hzero : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * K + Real.exp (-(n : ℝ)) * K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * K) atTop (𝓝 (0 * K)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const K
    simpa using h1.add h1
  have h5 := le_of_tendsto_of_tendsto ((hat x).sub (hat 0)).abs hzero (Eventually.of_forall hclose)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h5)

/-! ### The least probability -/

/-- The least probability of a configuration in a cube. -/
theorem exists_min_prob {β : ℝ} (hβ : 0 ≤ β) : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, 1 ≤ r → ∀ (ξ : Site → Bool) (σ : Config (cube r)),
    Real.exp (-(B * (r : ℝ) ^ 3)) ≤ isingMeasure (cube r) (uniform β) (fun _ => 0) ξ σ := by
  refine ⟨27 * (12 * β + Real.log 2), by positivity, fun r hr ξ => ?_⟩
  set Λ := cube r with hΛ
  intro σ
  set n : ℝ := (Λ.card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  have habs : ∀ b, |spin b| = 1 := fun b => by cases b <;> simp [spin]
  have hE : ∀ τ : Config Λ, |isingEnergy Λ (uniform β) (fun _ => 0) ξ τ| ≤ 6 * β * n := fun τ => by
    unfold isingEnergy
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        |∑ x ∈ edgeBases Λ i, uniform β x i * spin (extend τ ξ x) * spin (extend τ ξ (x + unitVec i))| ≤ 2 * n * β := fun i _ => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ β fun x _ => ?_).trans ?_
      · rw [abs_mul, abs_mul, habs, habs, mul_one, mul_one]
        exact (abs_of_nonneg hβ).le
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hβ
        have h2 : (edgeBases Λ i).card ≤ 2 * Λ.card := by
          rw [two_mul]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        rw [hn]
        exact_mod_cast h2
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hZ : ∑ τ : Config Λ, isingWeight Λ (uniform β) (fun _ => 0) ξ τ ≤ Real.exp (n * Real.log 2) * Real.exp (6 * β * n) := by
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (6 * β * n)) fun τ _ => Real.exp_le_exp.mpr (abs_le.mp (hE τ)).2).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, mul_comm n, ← Real.rpow_def_of_pos two_pos, hn,
      Real.rpow_natCast]
    push_cast
    rfl
  have hcard : n ≤ 27 * (r : ℝ) ^ 3 := by
    have h1 : Λ.card = (2 * r + 1) ^ 3 := by
      rw [hΛ, cube, Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    have h2 : (2 * r + 1) ^ 3 ≤ (3 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (Λ.card : ℝ) ≤ ((3 * r) ^ 3 : ℕ) := by
      rw [h1]
      exact_mod_cast h2
    rw [hn]
    refine h3.trans (le_of_eq ?_)
    push_cast
    ring
  unfold isingMeasure
  have hZ0 : 0 < ∑ τ : Config Λ, isingWeight Λ (uniform β) (fun _ => 0) ξ τ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [le_div_iff₀ hZ0]
  refine (mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans ?_
  unfold isingWeight
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (abs_le.mp (hE σ)).1
  have h2 : 0 ≤ 12 * β + Real.log 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hcard h2
  linarith

/-! ### The choice of the scale -/

/-- The choice of the scale `r` of the order `(t / log t)^(1 / η)`. -/
theorem exists_rate_constant {η p A D : ℝ} (hη : 0 < η) (hp : 0 < p) (hA : 0 < A) (hD : 0 ≤ D) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t g : ℝ, 2 ≤ t → g ≤ 1 →
      (∀ r : ℕ, 2 ≤ r → g ≤ D * (r : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-t / (A * (r : ℝ) ^ η)) + D * (r : ℝ) ^ (-(p / 2))) →
      g ≤ C * (Real.log t / t) ^ (p / (2 * η)) := by
  set b := p / (2 * η) with hb
  set a := 3 / (2 * η) with ha
  have hb0 : 0 < b := by positivity
  have ha0 : 0 < a := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := 1 / (A * (a + b)) with hc
  have hc0 : 0 < c := by positivity
  set δ := (c / 2 ^ η) ^ b with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨D * ((c / Real.log 2) ^ a * (1 / Real.log 2) ^ b + 2 ^ (p / 2) * (1 / c) ^ b) + δ⁻¹, by positivity, fun t g ht hg h => ?_⟩
  have ht0 : 0 < t := by linarith
  have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have hlog0 : 0 < Real.log t := hl2.trans_le hlog
  set s := Real.log t / t with hs
  have hs0 : 0 < s := div_pos hlog0 ht0
  have hsb : 0 < s ^ b := Real.rpow_pos_of_pos hs0 b
  set y := (c / s) ^ (1 / η) with hy
  have hcs : 0 < c / s := div_pos hc0 hs0
  have hy0 : 0 < y := Real.rpow_pos_of_pos hcs _
  have hyη : y ^ η = c / s := by rw [hy, ← Real.rpow_mul hcs.le, one_div, inv_mul_cancel₀ hη.ne', Real.rpow_one]
  have hsmall : 0 ≤ D * ((c / Real.log 2) ^ a * (1 / Real.log 2) ^ b + 2 ^ (p / 2) * (1 / c) ^ b) * s ^ b := by positivity
  rw [add_mul]
  by_cases hy2 : y < 2
  · have h1 : c / 2 ^ η ≤ s := by
      have h2 := Real.rpow_le_rpow hy0.le hy2.le hη.le
      rw [hyη, div_le_iff₀ hs0] at h2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : δ ≤ s ^ b := Real.rpow_le_rpow (by positivity) h1 hb0.le
    have h4 : 1 ≤ δ⁻¹ * s ^ b := by
      rw [inv_mul_eq_div, one_le_div hδ0]
      exact h3
    linarith
  · push Not at hy2
    set r := ⌊y⌋₊ with hr
    have hr2 : 2 ≤ r := Nat.le_floor (by exact_mod_cast hy2)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hry : (r : ℝ) ≤ y := Nat.floor_le hy0.le
    have hyr : y / 2 ≤ r := by
      have := Nat.lt_floor_add_one y
      rw [← hr] at this
      linarith
    have h1 := h r hr2
    -- the first term
    have h2 : (r : ℝ) ^ (3 / 2 : ℝ) ≤ (c / s) ^ a := by
      refine (Real.rpow_le_rpow hr0.le hry (by norm_num)).trans (le_of_eq ?_)
      rw [hy, ← Real.rpow_mul hcs.le]
      congr 1
      rw [ha]
      field_simp
    have h3 : Real.exp (-t / (A * (r : ℝ) ^ η)) ≤ Real.exp (-((a + b) * Real.log t)) := by
      refine Real.exp_le_exp.mpr ?_
      have h4 : (r : ℝ) ^ η ≤ c / s := by
        rw [← hyη]
        exact Real.rpow_le_rpow hr0.le hry hη.le
      have h5 : 0 < A * (r : ℝ) ^ η := by positivity
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ h5]
      have h6 : (a + b) * Real.log t * (A * (c / s)) = t := by
        rw [hc, hs]
        field_simp
      have h7 : 0 ≤ (a + b) * Real.log t := by positivity
      calc (a + b) * Real.log t * (A * (r : ℝ) ^ η) ≤ (a + b) * Real.log t * (A * (c / s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hA.le) h7
        _ = t := h6
    have h4 : (c / s) ^ a * Real.exp (-((a + b) * Real.log t)) ≤ (c / Real.log 2) ^ a * (1 / Real.log 2) ^ b * s ^ b := by
      have h5 : Real.exp (-((a + b) * Real.log t)) = (1 / t) ^ a * (1 / t) ^ b := by
        rw [← Real.rpow_add (by positivity), Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]
        congr 1
        ring
      have h6 : (c / s) ^ a * (1 / t) ^ a ≤ (c / Real.log 2) ^ a := by
        rw [← Real.mul_rpow hcs.le (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ ha0.le
        rw [show c / s * (1 / t) = c / Real.log t by rw [hs]; field_simp]
        exact div_le_div_of_nonneg_left hc0.le hl2 hlog
      have h7 : (1 / t) ^ b ≤ (1 / Real.log 2) ^ b * s ^ b := by
        rw [← Real.mul_rpow (by positivity) hs0.le]
        refine Real.rpow_le_rpow (by positivity) ?_ hb0.le
        rw [hs, div_mul_div_comm, one_mul, div_le_div_iff₀ ht0 (by positivity)]
        nlinarith
      rw [h5, ← mul_assoc, mul_assoc ((c / Real.log 2) ^ a)]
      exact mul_le_mul h6 h7 (by positivity) (by positivity)
    have h5 : (r : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-t / (A * (r : ℝ) ^ η)) ≤ (c / Real.log 2) ^ a * (1 / Real.log 2) ^ b * s ^ b :=
      (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)).trans h4
    -- the second term
    have h6 : (r : ℝ) ^ (-(p / 2)) ≤ 2 ^ (p / 2) * (1 / c) ^ b * s ^ b := by
      have h7 : (y / 2) ^ (p / 2) ≤ (r : ℝ) ^ (p / 2) := Real.rpow_le_rpow (by positivity) hyr (by positivity)
      have h8 : y ^ (p / 2) = (c / s) ^ b := by
        rw [hy, ← Real.rpow_mul hcs.le]
        congr 1
        rw [hb]
        field_simp
      have h9 : ((y / 2) ^ (p / 2))⁻¹ = 2 ^ (p / 2) * (1 / c) ^ b * s ^ b := by
        rw [Real.div_rpow hy0.le (by norm_num), h8, inv_div, mul_assoc, ← Real.mul_rpow (by positivity) hs0.le, div_eq_mul_inv,
          ← Real.inv_rpow hcs.le]
        congr 2
        rw [inv_div]
        ring
      rw [Real.rpow_neg hr0.le, ← h9]
      exact inv_anti₀ (by positivity) h7
    have h7 := mul_le_mul_of_nonneg_left h5 hD
    have h8 := mul_le_mul_of_nonneg_left h6 hD
    have h9 : 0 ≤ δ⁻¹ * s ^ b := by positivity
    have h10 : D * ((c / Real.log 2) ^ a * (1 / Real.log 2) ^ b + 2 ^ (p / 2) * (1 / c) ^ b) * s ^ b =
        D * ((c / Real.log 2) ^ a * (1 / Real.log 2) ^ b * s ^ b) + D * (2 ^ (p / 2) * (1 / c) ^ b * s ^ b) := by ring
    rw [h10]
    rw [← mul_assoc] at h7
    linarith

end CriticalGlauber
