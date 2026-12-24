-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.SiteKernel

/-!
# The updates as operators on the continuous functions, and their influence on single spins

The space `Observable` of the continuous functions of all spins has the maximum norm.

* `siteOp β x` is the update of the spin at `x`, a contraction of `Observable`.
* `osc y G` is the largest change of `G` when the spin at `y` is flipped.  Then `‖E_x G - G‖ ≤ osc x G`,
  `osc x (E_x G) = 0`, and `osc y (E_x G) ≤ osc y G + osc x G`, the second term only for neighbours `y` of `x`.
* `OscBound G M` says that `∑ y, e^{|y|} osc y G ≤ M`.  The sum of the updates in a finite set `Λ` multiplies such a
  bound by at most `|Λ| + 6 e` (`OscBound.siteSum`).
-/

@[expose] public section

namespace CriticalGlauber

/-- The continuous functions of the spins on `ℤ³`, with the maximum norm. -/
abbrev Observable : Type := C(Site → Bool, ℝ)

/-! ### The largest change of a function under one flip -/

/-- The flip of the spin at `y`. -/
def flipMap (y : Site) : C(Site → Bool, Site → Bool) where
  toFun ξ := Function.update ξ y (!ξ y)
  continuous_toFun := continuous_id.update y (continuous_of_discreteTopology.comp (continuous_apply y))

/-- The largest change of `G` when the spin at `y` is flipped. -/
noncomputable def osc (y : Site) (G : Observable) : ℝ := ‖G.comp (flipMap y) - G‖

theorem osc_nonneg (y : Site) (G : Observable) : 0 ≤ osc y G := norm_nonneg _

theorem continuous_osc (y : Site) : Continuous (osc y) :=
  ((ContinuousMap.continuous_precomp (flipMap y)).sub continuous_id).norm

theorem osc_zero (y : Site) : osc y 0 = 0 := by
  simp [osc]

theorem osc_add_le (y : Site) (G H : Observable) : osc y (G + H) ≤ osc y G + osc y H := by
  have heq : (G + H).comp (flipMap y) - (G + H) = (G.comp (flipMap y) - G) + (H.comp (flipMap y) - H) := by
    ext ξ
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.comp_apply]
    ring
  unfold osc
  rw [heq]
  exact norm_add_le _ _

theorem osc_smul (y : Site) (c : ℝ) (G : Observable) : osc y (c • G) = |c| * osc y G := by
  have heq : (c • G).comp (flipMap y) - c • G = c • (G.comp (flipMap y) - G) := by
    ext ξ
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply, smul_eq_mul]
    ring
  unfold osc
  rw [heq, norm_smul, Real.norm_eq_abs]

theorem osc_sum_le {ι : Type*} (y : Site) (s : Finset ι) (G : ι → Observable) :
    osc y (∑ k ∈ s, G k) ≤ ∑ k ∈ s, osc y (G k) :=
  Finset.le_sum_of_subadditive (osc y) (osc_zero y).le (osc_add_le y) s G

/-- Two configurations that differ only at `y` have values that differ by at most `osc y G`. -/
theorem abs_update_sub_le_osc (y : Site) (G : Observable) (ξ : Site → Bool) (b : Bool) :
    |G (Function.update ξ y b) - G ξ| ≤ osc y G := by
  by_cases hb : b = ξ y
  · rw [hb, Function.update_eq_self, sub_self, abs_zero]
    exact osc_nonneg y G
  · have hb' : b = !ξ y := by
      revert hb
      cases b <;> cases ξ y <;> simp
    rw [hb']
    exact (G.comp (flipMap y) - G).norm_coe_le_norm ξ

theorem abs_update_sub_update_le_osc (y : Site) (G : Observable) (ξ : Site → Bool) (b b' : Bool) :
    |G (Function.update ξ y b) - G (Function.update ξ y b')| ≤ osc y G := by
  have h1 := abs_update_sub_le_osc y G (Function.update ξ y b') b
  rwa [Function.update_idem] at h1

/-- A bound for all flips at `y` is a bound for `osc y G`. -/
theorem osc_le {y : Site} {G : Observable} {M : ℝ} (hM : 0 ≤ M)
    (hG : ∀ (ξ : Site → Bool) (b : Bool), |G (Function.update ξ y b) - G ξ| ≤ M) : osc y G ≤ M :=
  (ContinuousMap.norm_le _ hM).2 fun ξ => hG ξ _

/-- A function that does not depend on the spin at `y` has `osc y G = 0`. -/
theorem osc_eq_zero_of_dependsOn {S : Set Site} {G : Observable} (hG : _root_.DependsOn (G : (Site → Bool) → ℝ) S)
    {y : Site} (hy : y ∉ S) : osc y G = 0 := by
  refine le_antisymm (osc_le le_rfl fun ξ b => ?_) (osc_nonneg y G)
  rw [hG fun z hz => Function.update_of_ne (fun hzy : z = y => hy (hzy ▸ hz)) b ξ, sub_self, abs_zero]

/-! ### The update of one spin -/

/-- The heat-bath update of the spin at `x`, as an operator on the continuous functions. -/
noncomputable def siteOp (β : ℝ) (x : Site) : Observable →L[ℝ] Observable :=
  LinearMap.mkContinuous
    { toFun := fun G => ⟨kernelMean β {x} G, continuous_kernelMean_single β x G.continuous⟩
      map_add' := fun G H => by
        ext ξ
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, kernelMean_single]
        ring
      map_smul' := fun c G => by
        ext ξ
        simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, kernelMean_single, smul_eq_mul, RingHom.id_apply]
        ring } 1
    fun G => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg G)).2 fun ξ => ?_
      have hp0 := plusProb_pos β x ξ
      have hp1 := plusProb_lt_one β x ξ
      have h1 := abs_le.1 (G.norm_coe_le_norm (Function.update ξ x true))
      have h2 := abs_le.1 (G.norm_coe_le_norm (Function.update ξ x false))
      change |kernelMean β {x} G ξ| ≤ ‖G‖
      rw [kernelMean_single, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hp0.le, mul_le_mul_of_nonneg_left h1.2 hp0.le,
        mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 hp1.le), mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hp1.le)]

theorem coe_siteOp (β : ℝ) (x : Site) (G : Observable) : ⇑(siteOp β x G) = kernelMean β {x} G := rfl

theorem siteOp_apply (β : ℝ) (x : Site) (G : Observable) (ξ : Site → Bool) :
    siteOp β x G ξ = plusProb β x ξ * G (Function.update ξ x true) +
      (1 - plusProb β x ξ) * G (Function.update ξ x false) :=
  kernelMean_single β x G ξ

theorem norm_siteOp_le (β : ℝ) (x : Site) : ‖siteOp β x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The update at `x` changes `G` by at most `osc x G`. -/
theorem norm_siteOp_sub_le (β : ℝ) (x : Site) (G : Observable) : ‖siteOp β x G - G‖ ≤ osc x G := by
  refine (ContinuousMap.norm_le _ (osc_nonneg x G)).2 fun ξ => ?_
  have hp0 := plusProb_pos β x ξ
  have hp1 := plusProb_lt_one β x ξ
  have h1 := abs_le.1 (abs_update_sub_le_osc x G ξ true)
  have h2 := abs_le.1 (abs_update_sub_le_osc x G ξ false)
  rw [ContinuousMap.sub_apply, siteOp_apply, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hp0.le, mul_le_mul_of_nonneg_left h1.2 hp0.le,
    mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 hp1.le), mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hp1.le)]

/-- After the update at `x` the function no longer depends on the spin at `x`. -/
theorem osc_siteOp_self (β : ℝ) (x : Site) (G : Observable) : osc x (siteOp β x G) = 0 := by
  refine le_antisymm (osc_le le_rfl fun ξ b => ?_) (osc_nonneg x _)
  rw [siteOp_apply, siteOp_apply, plusProb_update β (self_notMem_neighbours x), Function.update_idem,
    Function.update_idem, sub_self, abs_zero]

/-- The update at `x` keeps `osc y`, except that the neighbours `y` of `x` can gain `osc x G`. -/
theorem osc_siteOp_le (β : ℝ) {x y : Site} (hyx : y ≠ x) (G : Observable) :
    osc y (siteOp β x G) ≤ osc y G + if y ∈ neighbours x then osc x G else 0 := by
  have hx0 := osc_nonneg x G
  have hy0 := osc_nonneg y G
  refine osc_le (by split_ifs <;> linarith) fun ξ b => ?_
  have hp0 := plusProb_pos β x (Function.update ξ y b)
  have hp1 := plusProb_lt_one β x (Function.update ξ y b)
  have hq0 := plusProb_pos β x ξ
  have hq1 := plusProb_lt_one β x ξ
  have h1 := abs_update_sub_le_osc y G (Function.update ξ x true) b
  have h2 := abs_update_sub_le_osc y G (Function.update ξ x false) b
  have h3 := abs_update_sub_update_le_osc x G ξ true false
  rw [siteOp_apply, siteOp_apply, Function.update_comm hyx, Function.update_comm hyx]
  have hsplit : ∀ p q a a' c c' : ℝ, p * a' + (1 - p) * c' - (q * a + (1 - q) * c) =
      p * (a' - a) + (1 - p) * (c' - c) + (p - q) * (a - c) := fun p q a a' c c' => by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hp0.le, mul_le_mul_of_nonneg_left h1.2 hp0.le,
      mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 hp1.le), mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hp1.le)]
  · split_ifs with hy
    · rw [abs_mul]
      have hpq : |plusProb β x (Function.update ξ y b) - plusProb β x ξ| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      exact (mul_le_mul hpq h3 (abs_nonneg _) zero_le_one).trans (one_mul _).le
    · rw [plusProb_update β hy, sub_self, zero_mul, abs_zero]

/-- A function of the spins in `S` does not change by an update outside `S`. -/
theorem siteOp_eq_self (β : ℝ) {S : Set Site} {G : Observable}
    (hG : _root_.DependsOn (G : (Site → Bool) → ℝ) S) {x : Site} (hx : x ∉ S) : siteOp β x G = G := by
  have h1 := norm_siteOp_sub_le β x G
  rw [osc_eq_zero_of_dependsOn hG hx] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-! ### Weighted sums of the changes -/

/-- The weight `e^{|y|}` of a site. -/
noncomputable def siteWeight (y : Site) : ℝ := Real.exp ‖y‖

theorem siteWeight_pos (y : Site) : 0 < siteWeight y := Real.exp_pos _

/-- The weights of neighbours differ by a factor of at most `e`. -/
theorem siteWeight_le_of_mem_neighbours {x y : Site} (hy : y ∈ neighbours x) :
    siteWeight y ≤ Real.exp 1 * siteWeight x := by
  have hunit : ∀ i : Fin 3, ‖unitVec i‖ ≤ 1 := fun i => by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp [unitVec]
    · simp [unitVec, hj]
  have hnorm : ‖y‖ ≤ 1 + ‖x‖ := by
    simp only [neighbours, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · linarith [norm_add_le x (unitVec i), hunit i]
    · linarith [norm_sub_le x (unitVec i), hunit i]
  unfold siteWeight
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 hnorm

theorem sum_neighbours_siteWeight_le (x : Site) :
    ∑ y ∈ neighbours x, siteWeight y ≤ 6 * Real.exp 1 * siteWeight x := by
  have hw : 0 ≤ Real.exp 1 * siteWeight x := (mul_pos (Real.exp_pos _) (siteWeight_pos x)).le
  calc ∑ y ∈ neighbours x, siteWeight y ≤ (neighbours x).card • (Real.exp 1 * siteWeight x) :=
        Finset.sum_le_card_nsmul _ _ _ fun y hy => siteWeight_le_of_mem_neighbours hy
    _ ≤ 6 * (Real.exp 1 * siteWeight x) := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_neighbours_le x) hw
    _ = 6 * Real.exp 1 * siteWeight x := by ring

/-- The weighted sum `∑ y ∈ A, e^{|y|} osc y G` over a finite set. -/
noncomputable def oscSum (A : Finset Site) (G : Observable) : ℝ := ∑ y ∈ A, siteWeight y * osc y G

/-- The bound `∑ y, e^{|y|} osc y G ≤ M` for the sum over all sites. -/
def OscBound (G : Observable) (M : ℝ) : Prop := ∀ A : Finset Site, oscSum A G ≤ M

theorem OscBound.nonneg {G : Observable} {M : ℝ} (hG : OscBound G M) : 0 ≤ M := by
  simpa [oscSum] using hG ∅

theorem continuous_oscSum (A : Finset Site) : Continuous (oscSum A) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_osc y)

theorem oscSum_smul (A : Finset Site) (c : ℝ) (G : Observable) : oscSum A (c • G) = |c| * oscSum A G := by
  unfold oscSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [osc_smul]; ring

theorem oscSum_sum_le {ι : Type*} (A : Finset Site) (s : Finset ι) (G : ι → Observable) :
    oscSum A (∑ k ∈ s, G k) ≤ ∑ k ∈ s, oscSum A (G k) := by
  unfold oscSum
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (osc_sum_le y s G) (siteWeight_pos y).le

/-- A function of finitely many spins has a finite weighted sum. -/
theorem oscBound_of_dependsOn {S : Finset Site} {G : Observable}
    (hG : _root_.DependsOn (G : (Site → Bool) → ℝ) (S : Set Site)) : OscBound G (oscSum S G) := by
  classical
  intro A
  have hzero : oscSum (A \ S) G = 0 := Finset.sum_eq_zero fun y hy => by
    rw [osc_eq_zero_of_dependsOn hG (fun hyS => (Finset.mem_sdiff.1 hy).2 hyS), mul_zero]
  have hinter : oscSum (A ∩ S) G ≤ oscSum S G :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ =>
      mul_nonneg (siteWeight_pos y).le (osc_nonneg y G)
  have hsplit : oscSum (A \ S) G + oscSum (A ∩ S) G = oscSum A G := by
    rw [← Finset.sdiff_inter_self_left A S]
    exact Finset.sum_sdiff Finset.inter_subset_left
  linarith

/-- One update at `x` adds at most `6 e · e^{|x|} osc x G` to the weighted sum. -/
theorem oscSum_siteOp_le (β : ℝ) (A : Finset Site) (x : Site) (G : Observable) :
    oscSum A (siteOp β x G) ≤ oscSum A G + 6 * Real.exp 1 * (siteWeight x * osc x G) := by
  classical
  have hterm : ∀ y ∈ A, siteWeight y * osc y (siteOp β x G) ≤
      siteWeight y * osc y G + if y ∈ neighbours x then siteWeight y * osc x G else 0 := by
    intro y _
    have hw := (siteWeight_pos y).le
    by_cases hyx : y = x
    · subst hyx
      rw [osc_siteOp_self, mul_zero, ite_eq_right (self_notMem_neighbours y), add_zero]
      exact mul_nonneg hw (osc_nonneg y G)
    · refine (mul_le_mul_of_nonneg_left (osc_siteOp_le β hyx G) hw).trans (le_of_eq ?_)
      split_ifs <;> ring
  have hnbr : ∑ y ∈ A, (if y ∈ neighbours x then siteWeight y * osc x G else 0) ≤
      ∑ y ∈ neighbours x, siteWeight y * osc x G := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => (Finset.mem_filter.1 hy).2) fun y _ _ => ?_
    exact mul_nonneg (siteWeight_pos y).le (osc_nonneg x G)
  calc oscSum A (siteOp β x G)
      ≤ oscSum A G + ∑ y ∈ A, (if y ∈ neighbours x then siteWeight y * osc x G else 0) := by
        unfold oscSum
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm
    _ ≤ oscSum A G + (∑ y ∈ neighbours x, siteWeight y) * osc x G := by
        rw [Finset.sum_mul]
        exact add_le_add le_rfl hnbr
    _ ≤ oscSum A G + 6 * Real.exp 1 * siteWeight x * osc x G :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (sum_neighbours_siteWeight_le x) (osc_nonneg x G))
    _ = oscSum A G + 6 * Real.exp 1 * (siteWeight x * osc x G) := by ring

/-! ### The sum of the updates in a finite set -/

/-- The sum of the updates at the sites of `Λ`. -/
noncomputable def siteSum (β : ℝ) (Λ : Finset Site) : Observable →L[ℝ] Observable := ∑ x ∈ Λ, siteOp β x

theorem siteSum_apply (β : ℝ) (Λ : Finset Site) (G : Observable) : siteSum β Λ G = ∑ x ∈ Λ, siteOp β x G := by
  simp [siteSum]

theorem norm_siteSum_le (β : ℝ) (Λ : Finset Site) : ‖siteSum β Λ‖ ≤ Λ.card := by
  unfold siteSum
  refine (norm_sum_le Λ fun x => siteOp β x).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun x _ => norm_siteOp_le β x).trans ?_
  simp

theorem OscBound.siteSum {G : Observable} {M : ℝ} (hG : OscBound G M) (β : ℝ) (Λ : Finset Site) :
    OscBound (siteSum β Λ G) ((Λ.card + 6 * Real.exp 1) * M) := by
  intro A
  rw [siteSum_apply]
  calc oscSum A (∑ x ∈ Λ, siteOp β x G) ≤ ∑ x ∈ Λ, oscSum A (siteOp β x G) := oscSum_sum_le A Λ _
    _ ≤ ∑ x ∈ Λ, (M + 6 * Real.exp 1 * (siteWeight x * osc x G)) :=
        Finset.sum_le_sum fun x _ => (oscSum_siteOp_le β A x G).trans (add_le_add (hG A) le_rfl)
    _ = Λ.card * M + 6 * Real.exp 1 * oscSum Λ G := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rfl
    _ ≤ Λ.card * M + 6 * Real.exp 1 * M :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hG Λ) (by positivity))
    _ = (Λ.card + 6 * Real.exp 1) * M := by ring

theorem OscBound.siteSum_pow {G : Observable} {M : ℝ} (hG : OscBound G M) (β : ℝ) (Λ : Finset Site) (k : ℕ) :
    OscBound ((CriticalGlauber.siteSum β Λ ^ k) G) ((Λ.card + 6 * Real.exp 1) ^ k * M) := by
  induction k with
  | zero => simpa using hG
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc]
    exact ih.siteSum β Λ

end CriticalGlauber
