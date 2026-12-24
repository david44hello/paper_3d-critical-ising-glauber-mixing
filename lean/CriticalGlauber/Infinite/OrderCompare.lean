-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.PlusAt

/-!
# Positivity and comparison of the dynamics in finite sets

* `evolution_nonneg`, `evolution_one`: the dynamics in a finite set is positive and keeps the constants.
* `evolution_le_evolution`: for `β ≥ 0`, an increasing `F` and initial configurations `σ ≤ τ`, the dynamics in `Λ` from
  `σ` stays below the dynamics in `Λ'` from `τ`, if `τ` is plus on `Λ \ Λ'` and `σ` is minus on `Λ' \ Λ`.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

/-! ### The series and the limit at one configuration -/

theorem opExp_hasSum_apply (A : Observable →L[ℝ] Observable) (t : ℝ) (F : Observable) (ξ : Site → Bool) :
    HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ) * (A ^ k) F ξ) (NormedSpace.exp (t • A) F ξ) :=
  (ContinuousMap.evalCLM ℝ ξ).hasSum (opExp_hasSum A t F)

theorem tendsto_evolution_apply (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) (ξ : Site → Bool) :
    Tendsto (fun n : ℕ => evolution β (cube n) t F ξ) atTop (𝓝 (limitEvolution β t F ξ)) :=
  ((ContinuousMap.evalCLM ℝ ξ).continuous.tendsto _).comp (tendsto_evolution β ht F)

/-! ### Positivity and constants -/

theorem siteOp_nonneg (β : ℝ) (x : Site) {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ) (ξ : Site → Bool) :
    0 ≤ siteOp β x F ξ := by
  rw [siteOp_apply]
  exact add_nonneg (mul_nonneg (plusProb_pos β x ξ).le (hF _))
    (mul_nonneg (sub_nonneg.2 (plusProb_lt_one β x ξ).le) (hF _))

theorem siteSum_pow_nonneg (β : ℝ) (Λ : Finset Site) {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ) (k : ℕ) :
    ∀ ξ, 0 ≤ (siteSum β Λ ^ k) F ξ := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    intro ξ
    rw [pow_succ', mul_apply_eq_comp, siteSum_apply, ContinuousMap.sum_apply]
    exact Finset.sum_nonneg fun x _ => siteOp_nonneg β x ih ξ

theorem evolution_nonneg (β : ℝ) (Λ : Finset Site) {t : ℝ} (ht : 0 ≤ t) {F : Observable} (hF : ∀ ξ, 0 ≤ F ξ)
    (ξ : Site → Bool) : 0 ≤ evolution β Λ t F ξ := by
  rw [evolution_apply, ContinuousMap.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le ((opExp_hasSum_apply _ t F ξ).nonneg fun k =>
    mul_nonneg (by positivity) (siteSum_pow_nonneg β Λ hF k ξ))

theorem evolution_one (β : ℝ) (Λ : Finset Site) (t : ℝ) : evolution β Λ t 1 = 1 := by
  have hgen : generator β Λ 1 = 0 := by
    rw [generator_apply]
    refine Finset.sum_eq_zero fun x _ => sub_eq_zero.2 ?_
    exact siteOp_eq_self β (S := ∅) (fun _ _ _ => rfl) (Set.notMem_empty x)
  have h1 := opExp_hasSum (generator β Λ) t (1 : Observable)
  refine h1.unique ?_
  have h2 := hasSum_single (f := fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (generator β Λ ^ k) (1 : Observable)) 0
    fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_eq_add_one, pow_succ (generator β Λ), mul_apply_eq_comp, hgen, map_zero, smul_zero]
  simpa using h2

/-! ### The sum of the updates in `Λ`, with the identity for the other sites of `U` -/

/-- The sum over `x ∈ U` of the update at `x` if `x ∈ Λ`, and of the identity otherwise. -/
noncomputable def paddedSum (β : ℝ) (Λ U : Finset Site) : Observable →L[ℝ] Observable :=
  ∑ x ∈ U, if x ∈ Λ then siteOp β x else 1

theorem paddedSum_apply (β : ℝ) (Λ U : Finset Site) (G : Observable) (ξ : Site → Bool) :
    paddedSum β Λ U G ξ = ∑ x ∈ U, (if x ∈ Λ then siteOp β x else 1) G ξ := by
  unfold paddedSum
  rw [ContinuousLinearMap.sum_apply, ContinuousMap.sum_apply]

theorem generator_eq_paddedSum (β : ℝ) {Λ U : Finset Site} (hΛ : Λ ⊆ U) :
    generator β Λ = paddedSum β Λ U - (U.card : ℝ) • 1 := by
  have h1 : paddedSum β Λ U - (U.card : ℝ) • 1 =
      ∑ x ∈ U, ((if x ∈ Λ then siteOp β x else 1) - (1 : Observable →L[ℝ] Observable)) := by
    unfold paddedSum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  rw [h1]
  unfold generator
  refine (Finset.sum_congr rfl fun x hx => ?_).trans (Finset.sum_subset hΛ fun x _ hx => ?_)
  · rw [if_pos hx]
  · rw [if_neg hx, sub_self]

theorem evolution_eq_paddedSum (β : ℝ) {Λ U : Finset Site} (hΛ : Λ ⊆ U) (t : ℝ) (G : Observable) :
    evolution β Λ t G = Real.exp (-((U.card : ℝ) * t)) • NormedSpace.exp (t • paddedSum β Λ U) G := by
  unfold evolution
  rw [generator_eq_paddedSum β hΛ]
  exact opExp_shift (paddedSum β Λ U) U.card t G

/-! ### Comparison -/

/-- The initial configurations `σ` for the dynamics in `Λ` and `τ` for the dynamics in `Λ'` that are compared. -/
structure Below (Λ Λ' : Finset Site) (σ τ : Site → Bool) : Prop where
  le : σ ≤ τ
  plus : ∀ x ∈ Λ, x ∉ Λ' → τ x = true
  minus : ∀ x ∈ Λ', x ∉ Λ → σ x = false

theorem Below.update {Λ Λ' : Finset Site} {σ τ : Site → Bool} (h : Below Λ Λ' σ τ) {x : Site} (hx : x ∈ Λ)
    (hx' : x ∈ Λ') (b : Bool) : Below Λ Λ' (Function.update σ x b) (Function.update τ x b) where
  le := update_le_update_iff.2 ⟨le_rfl, fun y _ => h.le y⟩
  plus y hy hy' := by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx' hy').symm]
    exact h.plus y hy hy'
  minus y hy hy' := by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hy').symm]
    exact h.minus y hy hy'

theorem Below.update_left {Λ Λ' : Finset Site} {σ τ : Site → Bool} (h : Below Λ Λ' σ τ) {x : Site} (hx : x ∈ Λ)
    (hx' : x ∉ Λ') (b : Bool) : Below Λ Λ' (Function.update σ x b) τ where
  le := update_le_iff.2 ⟨by rw [h.plus x hx hx']; exact Bool.le_true b, fun y _ => h.le y⟩
  plus := h.plus
  minus y hy hy' := by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hy').symm]
    exact h.minus y hy hy'

theorem Below.update_right {Λ Λ' : Finset Site} {σ τ : Site → Bool} (h : Below Λ Λ' σ τ) {x : Site} (hx : x ∉ Λ)
    (hx' : x ∈ Λ') (b : Bool) : Below Λ Λ' σ (Function.update τ x b) where
  le := le_update_iff.2 ⟨by rw [h.minus x hx' hx]; exact Bool.false_le b, fun y _ => h.le y⟩
  plus y hy hy' := by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx' hy').symm]
    exact h.plus y hy hy'
  minus := h.minus

theorem monotone_siteOp {β : ℝ} (hβ : 0 ≤ β) (x : Site) {G : Observable} (hG : Monotone G) :
    Monotone (siteOp β x G) :=
  monotone_kernelMean_single hβ x hG

/-- One update keeps the comparison. -/
theorem Below.siteOp_le {β : ℝ} (hβ : 0 ≤ β) {Λ Λ' : Finset Site} {G G' : Observable} (hG' : Monotone G')
    (hle : ∀ σ τ, Below Λ Λ' σ τ → G σ ≤ G' τ) (x : Site) {σ τ : Site → Bool} (h : Below Λ Λ' σ τ) :
    (if x ∈ Λ then siteOp β x else 1) G σ ≤ (if x ∈ Λ' then siteOp β x else 1) G' τ := by
  have hp0 := plusProb_pos β x σ
  have hp1 := plusProb_lt_one β x σ
  have hq0 := plusProb_pos β x τ
  have hq1 := plusProb_lt_one β x τ
  by_cases hx : x ∈ Λ <;> by_cases hx' : x ∈ Λ'
  · rw [if_pos hx, if_pos hx', siteOp_apply, siteOp_apply]
    have hp := monotone_plusProb hβ x h.le
    have h1 := hle _ _ (h.update hx hx' true)
    have h2 := hle _ _ (h.update hx hx' false)
    have h3 : G' (Function.update τ x false) ≤ G' (Function.update τ x true) :=
      hG' (update_le_update_iff.2 ⟨Bool.false_le _, fun y _ => le_rfl⟩)
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hp1.le),
      mul_le_mul_of_nonneg_right hp (sub_nonneg.2 h3)]
  · rw [if_pos hx, if_neg hx', siteOp_apply, one_apply_eq_self]
    nlinarith [mul_le_mul_of_nonneg_left (hle _ _ (h.update_left hx hx' true)) hp0.le,
      mul_le_mul_of_nonneg_left (hle _ _ (h.update_left hx hx' false)) (sub_nonneg.2 hp1.le)]
  · rw [if_neg hx, if_pos hx', siteOp_apply, one_apply_eq_self]
    nlinarith [mul_le_mul_of_nonneg_left (hle _ _ (h.update_right hx hx' true)) hq0.le,
      mul_le_mul_of_nonneg_left (hle _ _ (h.update_right hx hx' false)) (sub_nonneg.2 hq1.le)]
  · rw [if_neg hx, if_neg hx', one_apply_eq_self, one_apply_eq_self]
    exact hle σ τ h

theorem monotone_paddedSum_pow {β : ℝ} (hβ : 0 ≤ β) (Λ U : Finset Site) {F : Observable} (hF : Monotone F) (k : ℕ) :
    Monotone ((paddedSum β Λ U ^ k) F) := by
  induction k with
  | zero => simpa using hF
  | succ k ih =>
    intro σ τ hστ
    rw [pow_succ', mul_apply_eq_comp, paddedSum_apply, paddedSum_apply]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact monotone_siteOp hβ x ih hστ
    · exact ih hστ

theorem paddedSum_pow_le {β : ℝ} (hβ : 0 ≤ β) (Λ Λ' U : Finset Site) {F : Observable} (hF : Monotone F) (k : ℕ) :
    ∀ σ τ, Below Λ Λ' σ τ → (paddedSum β Λ U ^ k) F σ ≤ (paddedSum β Λ' U ^ k) F τ := by
  induction k with
  | zero => simpa using fun σ τ h => hF h.le
  | succ k ih =>
    intro σ τ h
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, paddedSum_apply, paddedSum_apply]
    exact Finset.sum_le_sum fun x _ => Below.siteOp_le hβ (monotone_paddedSum_pow hβ Λ' U hF k) ih x h

/-- **Comparison of the dynamics in two finite sets.** -/
theorem evolution_le_evolution {β : ℝ} (hβ : 0 ≤ β) {Λ Λ' : Finset Site} {t : ℝ} (ht : 0 ≤ t) {F : Observable}
    (hF : Monotone F) {σ τ : Site → Bool} (h : Below Λ Λ' σ τ) : evolution β Λ t F σ ≤ evolution β Λ' t F τ := by
  rw [evolution_eq_paddedSum β (Finset.subset_union_left (s₁ := Λ) (s₂ := Λ')),
    evolution_eq_paddedSum β (Finset.subset_union_right (s₁ := Λ) (s₂ := Λ')), ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact hasSum_le (fun k => mul_le_mul_of_nonneg_left (paddedSum_pow_le hβ Λ Λ' _ hF k σ τ h) (by positivity))
    (opExp_hasSum_apply _ t F σ) (opExp_hasSum_apply _ t F τ)

end CriticalGlauber
