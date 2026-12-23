-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.Exponential
public import CriticalGlauber.Infinite.SiteOperator
public import CriticalGlauber.Proofs.Closure

/-!
# The dynamics in a finite set as an exponential

For a finite set `Λ` let `generator β Λ = ∑ x ∈ Λ, (E_x - 1)` and `evolution β Λ t = exp (t • generator β Λ)`, both
bounded operators on the continuous functions of all spins.

* `heatBathSemigroup_eq_evolution`: the heat-bath semigroup in `Λ` with the boundary condition `ξ` is
  `evolution β Λ t`.  For the cubes this is `cubeDynamics_eq_evolution`, and `cubeDynamics_eq_exp` with the exponential
  written out.
* `norm_evolution_le`: `evolution β Λ t` is a contraction for `t ≥ 0`.
* `OscBound.evolution`: it multiplies the weighted sum of the changes under single flips by at most `e^{6 e t}`.
* `norm_evolution_sub_le`: if `Q_n ⊆ Λ ⊆ Λ'`, the evolutions in `Λ` and `Λ'` of a function `G` with `OscBound G M`
  differ by at most `t e^{-n} e^{6 e t} M`.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

/-! ### The generator and the evolution in a finite set -/

/-- The generator `∑ x ∈ Λ, (E_x - 1)` of the heat-bath dynamics in `Λ`. -/
noncomputable def generator (β : ℝ) (Λ : Finset Site) : Observable →L[ℝ] Observable := ∑ x ∈ Λ, (siteOp β x - 1)

/-- The operators on `Observable` form a topological ring.  Lean does not find this by itself. -/
instance isTopologicalRing_operator : IsTopologicalRing (Observable →L[ℝ] Observable) :=
  isTopologicalRing_opNorm (E := Observable)

/-- The dynamics in `Λ` as an operator on the continuous functions of all spins: `exp (t • generator β Λ)`. -/
noncomputable def evolution (β : ℝ) (Λ : Finset Site) (t : ℝ) : Observable →L[ℝ] Observable :=
  NormedSpace.exp (t • generator β Λ)

theorem generator_apply (β : ℝ) (Λ : Finset Site) (G : Observable) :
    generator β Λ G = ∑ x ∈ Λ, (siteOp β x G - G) := by
  simp [generator]

theorem generator_eq (β : ℝ) (Λ : Finset Site) : generator β Λ = siteSum β Λ - (Λ.card : ℝ) • 1 := by
  unfold generator siteSum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

theorem evolution_zero (β : ℝ) (Λ : Finset Site) (G : Observable) : evolution β Λ 0 G = G :=
  opExp_zero (generator β Λ) G

/-- The semigroup law in `Λ`. -/
theorem evolution_add (β : ℝ) (Λ : Finset Site) (s t : ℝ) (G : Observable) :
    evolution β Λ (s + t) G = evolution β Λ s (evolution β Λ t G) :=
  opExp_add (generator β Λ) s t G

theorem evolution_apply (β : ℝ) (Λ : Finset Site) (t : ℝ) (G : Observable) :
    evolution β Λ t G = Real.exp (-((Λ.card : ℝ) * t)) • NormedSpace.exp (t • siteSum β Λ) G := by
  unfold evolution
  rw [generator_eq]
  exact opExp_shift (siteSum β Λ) Λ.card t G

/-! ### Two bounds for the evolution -/

/-- The dynamics is a contraction in the maximum norm. -/
theorem norm_evolution_apply_le (β : ℝ) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) (G : Observable) :
    ‖evolution β Λ t G‖ ≤ ‖G‖ := by
  have hpow : ∀ k : ℕ, ‖(siteSum β Λ ^ k) G‖ ≤ (Λ.card : ℝ) ^ k * ‖G‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact ((siteSum β Λ).le_opNorm _).trans (mul_le_mul (norm_siteSum_le β Λ) ih (norm_nonneg _) (by positivity))
  have hexp : ‖NormedSpace.exp (t • siteSum β Λ) G‖ ≤ Real.exp (t * Λ.card) * ‖G‖ := by
    refine (opExp_hasSum (siteSum β Λ) t G).norm_le_of_bounded (hasSum_exp_bound t Λ.card ‖G‖) fun k => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hpow k) (by positivity)
  rw [evolution_apply, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add, mul_comm t, neg_add_cancel, Real.exp_zero, one_mul]

theorem norm_evolution_le (β : ℝ) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) : ‖evolution β Λ t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun G => by
    rw [one_mul]
    exact norm_evolution_apply_le β Λ ht G

/-- The dynamics spreads the dependence on single spins at a bounded rate. -/
theorem OscBound.evolution {G : Observable} {M : ℝ} (hG : OscBound G M) (β : ℝ) (Λ : Finset Site) {t : ℝ}
    (ht : 0 ≤ t) : OscBound (evolution β Λ t G) (Real.exp (6 * Real.exp 1 * t) * M) := by
  intro A
  have hM := hG.nonneg
  have hexp : oscSum A (NormedSpace.exp (t • CriticalGlauber.siteSum β Λ) G) ≤
      Real.exp (t * (Λ.card + 6 * Real.exp 1)) * M := by
    have hlim := ((continuous_oscSum A).tendsto _).comp (opExp_hasSum (CriticalGlauber.siteSum β Λ) t G)
    refine le_of_tendsto hlim (Eventually.of_forall fun s => ?_)
    refine (oscSum_sum_le A s _).trans ?_
    refine le_trans (Finset.sum_le_sum fun k _ => ?_)
      (sum_le_hasSum s (fun k _ => ?_) (hasSum_exp_bound t (Λ.card + 6 * Real.exp 1) M))
    · rw [oscSum_smul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hG.siteSum_pow β Λ k A) (by positivity)
    · positivity
  rw [evolution_apply, oscSum_smul, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-! ### The derivative in time, and two sets -/

theorem hasDerivAt_evolution (β : ℝ) (Λ : Finset Site) (G : Observable) (t : ℝ) :
    HasDerivAt (fun s => evolution β Λ s G) (evolution β Λ t (generator β Λ G)) t :=
  opExp_hasDerivAt (generator β Λ) t G

/-- The generators of two sets differ little on a function that depends little on the far spins. -/
theorem norm_generator_sub_le (β : ℝ) {n : ℕ} {Λ Λ' : Finset Site} (hn : cube n ⊆ Λ) (hΛ : Λ ⊆ Λ') {G : Observable}
    {M : ℝ} (hG : OscBound G M) : ‖generator β Λ' G - generator β Λ G‖ ≤ Real.exp (-n) * M := by
  classical
  have hdiff : generator β Λ' G - generator β Λ G = ∑ x ∈ Λ' \ Λ, (siteOp β x G - G) := by
    rw [generator_apply, generator_apply, ← Finset.sum_sdiff hΛ, add_sub_cancel_right]
  have hfar : ∀ x ∈ Λ' \ Λ, osc x G ≤ Real.exp (-n) * (siteWeight x * osc x G) := by
    intro x hx
    have hxn : (n : ℝ) ≤ ‖x‖ := by
      by_contra hlt
      push Not at hlt
      refine (Finset.mem_sdiff.1 hx).2 (hn ?_)
      unfold cube
      rw [Fintype.mem_piFinset]
      intro i
      have h1 := (norm_le_pi_norm x i).trans hlt.le
      rw [Int.norm_eq_abs, abs_le] at h1
      rw [Finset.mem_Icc]
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hone : 1 ≤ Real.exp (-n) * siteWeight x := by
      unfold siteWeight
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc osc x G = 1 * osc x G := (one_mul _).symm
      _ ≤ Real.exp (-n) * siteWeight x * osc x G := mul_le_mul_of_nonneg_right hone (osc_nonneg x G)
      _ = Real.exp (-n) * (siteWeight x * osc x G) := mul_assoc _ _ _
  rw [hdiff]
  calc ‖∑ x ∈ Λ' \ Λ, (siteOp β x G - G)‖ ≤ ∑ x ∈ Λ' \ Λ, Real.exp (-n) * (siteWeight x * osc x G) :=
        norm_sum_le_of_le _ fun x hx => (norm_siteOp_sub_le β x G).trans (hfar x hx)
    _ = Real.exp (-n) * oscSum (Λ' \ Λ) G := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-n) * M := mul_le_mul_of_nonneg_left (hG _) (Real.exp_pos _).le

/-- **Two sets.**  If `Q_n ⊆ Λ ⊆ Λ'`, the dynamics in `Λ` and in `Λ'` differ by at most `t e^{-n} e^{6 e t} M`. -/
theorem norm_evolution_sub_le (β : ℝ) {n : ℕ} {Λ Λ' : Finset Site} (hn : cube n ⊆ Λ) (hΛ : Λ ⊆ Λ') {G : Observable}
    {M : ℝ} (hG : OscBound G M) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolution β Λ' t G - evolution β Λ t G‖ ≤ Real.exp (-n) * (Real.exp (6 * Real.exp 1 * t) * M) * t := by
  refine opExp_sub_le (generator β Λ) (generator β Λ') G ht
    (fun s hs H => norm_evolution_apply_le β Λ' hs H) fun s hs hst => ?_
  refine (norm_generator_sub_le β hn hΛ (hG.evolution β Λ hs)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hG.nonneg) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left hst (by positivity)

/-! ### The heat-bath semigroup is the evolution -/

/-- One step of the heat-bath chain in `Λ` with the boundary condition `ξ`. -/
theorem heatBathStep_eq_siteSum (β : ℝ) (Λ : Finset Site) (ξ : Site → Bool) (G : Observable) (σ : Config Λ) :
    heatBathStep (isingMeasure Λ (uniform β) (fun _ => 0) ξ) (fun τ => G (extend τ ξ)) σ =
      siteSum β Λ G (extend σ ξ) / (Λ.card : ℝ) := by
  unfold heatBathStep
  rw [siteSum_apply, ContinuousMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h4_expect_cond, coe_siteOp]
  have hglue : (fun ρ : Config (Λ ∩ {x}) => G (extend (h4_glue {x} σ ρ) ξ)) = fun ρ => G (extend ρ (extend σ ξ)) :=
    funext fun ρ => by rw [h4_extend_glue]
  rw [hglue]
  change kernelMean β (Λ ∩ {x}) G (extend σ ξ) = _
  rw [Finset.inter_singleton_of_mem hx]

theorem heatBathStep_iterate_eq (β : ℝ) (Λ : Finset Site) (ξ : Site → Bool) (G : Observable) (k : ℕ) :
    (heatBathStep (isingMeasure Λ (uniform β) (fun _ => 0) ξ))^[k] (fun τ => G (extend τ ξ)) =
      fun σ => ((Λ.card : ℝ) ^ k)⁻¹ * (siteSum β Λ ^ k) G (extend σ ξ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext σ
    have h1 := heatBathStep_eq_siteSum β Λ ξ (((Λ.card : ℝ) ^ k)⁻¹ • (siteSum β Λ ^ k) G) σ
    rw [map_smul] at h1
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at h1
    rw [h1, pow_succ' (siteSum β Λ), mul_apply_eq_comp, pow_succ, mul_inv]
    ring

/-- **The heat-bath semigroup in `Λ` with the boundary condition `ξ` is `exp (t • generator β Λ)`.** -/
theorem heatBathSemigroup_eq_evolution (β : ℝ) {Λ : Finset Site} (hΛ : Λ.Nonempty) (t : ℝ) (G : Observable)
    (ξ : Site → Bool) (σ : Config Λ) :
    heatBathSemigroup (isingMeasure Λ (uniform β) (fun _ => 0) ξ) t (fun τ => G (extend τ ξ)) σ =
      evolution β Λ t G (extend σ ξ) := by
  have hcard : (Λ.card : ℝ) ≠ 0 := by exact_mod_cast hΛ.card_pos.ne'
  have h1 := ((ContinuousMap.evalCLM ℝ (extend σ ξ)).hasSum (opExp_hasSum (siteSum β Λ) t G)).mul_left
    (Real.exp (-((Λ.card : ℝ) * t)))
  unfold heatBathSemigroup
  rw [evolution_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine Eq.trans (tsum_congr fun k => ?_) h1.tsum_eq
  rw [heatBathStep_iterate_eq, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    smul_eq_mul, mul_pow]
  have hpow : (Λ.card : ℝ) ^ k ≠ 0 := pow_ne_zero k hcard
  field_simp

theorem extend_restrict_self (Λ : Finset Site) (ξ : Site → Bool) : extend (fun x : Λ => ξ x) ξ = ξ := by
  funext x
  simp [extend]

theorem cube_nonempty (n : ℕ) : (cube n).Nonempty :=
  ⟨0, by simp [cube]⟩

theorem cube_subset_cube {n m : ℕ} (hnm : n ≤ m) : cube n ⊆ cube m := by
  unfold cube
  refine Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc ?_ ?_
  · exact neg_le_neg (by exact_mod_cast hnm)
  · exact_mod_cast hnm

/-- **The dynamics in the cube `Q_n` with the spins outside frozen is `exp (t • generator β Q_n)`.** -/
theorem cubeDynamics_eq_evolution (β : ℝ) (n : ℕ) (t : ℝ) (G : Observable) (ξ : Site → Bool) :
    cubeDynamics β n t G ξ = evolution β (cube n) t G ξ := by
  unfold cubeDynamics
  rw [heatBathSemigroup_eq_evolution β (cube_nonempty n), extend_restrict_self]

/-- The same statement for a function with a proof that it is continuous, with the exponential written out. -/
theorem cubeDynamics_eq_exp (β : ℝ) (n : ℕ) (t : ℝ) {F : (Site → Bool) → ℝ} (hF : Continuous F) (ξ : Site → Bool) :
    cubeDynamics β n t F ξ = NormedSpace.exp (t • generator β (cube n)) (⟨F, hF⟩ : Observable) ξ :=
  cubeDynamics_eq_evolution β n t ⟨F, hF⟩ ξ

end CriticalGlauber
