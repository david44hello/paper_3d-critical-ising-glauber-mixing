-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Ising.Field.Influence
public import CriticalGlauber.Ising.Lattice.GHS
public import CriticalGlauber.Ising.Lattice.Averages

/-!
# The pair correlation in a cube with free and with plus boundary

1. `gibbsMean_spinProd_le_of_abs_le`: the mean of a product of spins does not decrease when the field `g` is replaced by a field
   `g' ≥ |g|` (Ginibre's form of Griffiths' second inequality).
2. `truncated_antitone`: the truncated pair correlation does not increase when a nonnegative field is multiplied by a larger
   number (Griffiths, Hurst and Sherman).
3. `stateCorr_le_boxCorr_add`: the pair correlation in infinite volume is at most the one in the free cube `Q_R` plus the product
   of the two means with plus boundary.
-/

@[expose] public section

open Finset Filter Topology

namespace CriticalGlauber.Ising

section Finite

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Griffiths' second inequality** for a field of any sign: the mean of a product of spins does not decrease when the field `g`
is replaced by a field that is at least `|g|`. -/
theorem gibbsMean_spinProd_le_of_abs_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g g' : V → ℝ) (hg : ∀ v, |g v| ≤ g' v)
    (e : V → ℕ) : gibbsMean J g (spinProd e) ≤ gibbsMean J g' (spinProd e) := by
  have hinv : ∀ σ : V → Bool, Function.Involutive fun (τ : V → Bool) v => σ v == τ v := by
    intro σ τ
    funext v
    change (σ v == (σ v == τ v)) = τ v
    cases σ v <;> cases τ v <;> rfl
  have hkey : 0 ≤ ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ) := by
    have hchange : ∀ σ : V → Bool,
        ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
          = ∑ τ, (1 - spinProd e τ) * (weight (fun u v => J u v + J u v * (spin (τ u) * spin (τ v)))
              (fun v => g' v + g v * spin (τ v)) σ * spinProd e σ) := by
      intro σ
      rw [← Equiv.sum_comp (hinv σ).toPerm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      change weight J g' σ * weight J g (fun v => σ v == τ v)
        * (spinProd e σ - spinProd e fun v => σ v == τ v) = _
      rw [weight_mul_weight_beq, spinProd_beq]
      ring
    simp only [hchange]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun τ _ => ?_
    rw [← Finset.mul_sum]
    refine mul_nonneg (sub_nonneg.mpr (spinProd_le_one e τ))
      (sum_weight_mul_spinProd_nonneg _ (fun u v => ?_) _ (fun v => ?_) e)
    · have := hJ u v
      cases τ u <;> cases τ v <;> norm_num [spin] <;> linarith
    · have := abs_le.mp (hg v)
      cases τ v <;> norm_num [spin] <;> linarith
  have hexpand : ∑ σ, ∑ ρ, weight J g' σ * weight J g ρ * (spinProd e σ - spinProd e ρ)
      = (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        - (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g' := by
    have h1 : (∑ σ, weight J g' σ * spinProd e σ) * partitionFn J g
        = ∑ σ, ∑ ρ, weight J g' σ * spinProd e σ * weight J g ρ := by
      rw [partitionFn, Finset.sum_mul_sum]
    have h2 : (∑ σ, weight J g σ * spinProd e σ) * partitionFn J g'
        = ∑ σ, ∑ ρ, weight J g' σ * (weight J g ρ * spinProd e ρ) := by
      rw [mul_comm, partitionFn, Finset.sum_mul_sum]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  rw [hexpand] at hkey
  unfold gibbsMean
  rw [div_le_div_iff₀ (partitionFn_pos J g) (partitionFn_pos J g')]
  linarith

/-- The derivative of a mean in the direction `φ` of the field is a covariance. -/
theorem hasDerivAt_gibbsMean_direction (J : V → V → ℝ) (φ : V → ℝ) (F : (V → Bool) → ℝ) (u : ℝ) :
    HasDerivAt (fun u => gibbsMean J (fun v => u * φ v) F)
      (gibbsMean J (fun v => u * φ v) (fun σ => F σ * linearSpin φ σ)
        - gibbsMean J (fun v => u * φ v) F * gibbsMean J (fun v => u * φ v) (linearSpin φ)) u := by
  have hpos := expMoment_pos J φ u
  have h := (hasDerivAt_weighted_exp J φ F u).div (hasDerivAt_expMoment J φ u) hpos.ne'
  have hfun : (fun u => gibbsMean J (fun v => u * φ v) F)
      = fun u => gibbsMean J (fun _ => 0) (fun σ => F σ * Real.exp (u * linearSpin φ σ)) / expMoment J φ u :=
    funext fun u => gibbsMean_tilt J φ u F
  rw [hfun]
  convert h using 1
  rw [gibbsMean_tilt J φ u F, gibbsMean_tilt J φ u fun σ => F σ * linearSpin φ σ]
  have key : ∀ a b t m : ℝ, m ≠ 0 → a / m - b / m * t = (a * m - b * (m * t)) / m ^ 2 := fun a b t m hm => by field_simp
  exact key _ _ _ _ hpos.ne'

theorem gibbsMean_mul_linearSpin (J : V → V → ℝ) (g φ : V → ℝ) (F : (V → Bool) → ℝ) :
    gibbsMean J g (fun σ => F σ * linearSpin φ σ) = ∑ z, φ z * gibbsMean J g fun σ => F σ * spin (σ z) := by
  simp only [← gibbsMean_const_mul]
  rw [← gibbsMean_sum]
  congr 1
  funext σ
  rw [linearSpin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- **The inequality of Griffiths, Hurst and Sherman**: the truncated pair correlation does not increase along a nonnegative
field. -/
theorem truncated_antitone (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (x y : V) :
    AntitoneOn (fun u : ℝ => gibbsMean J (fun v => u * φ v) (fun σ => spin (σ x) * spin (σ y))
      - spinMean J (fun v => u * φ v) x * spinMean J (fun v => u * φ v) y) (Set.Ici 0) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => gibbsMean J (fun v => u * φ v) (fun σ => spin (σ x) * spin (σ y))
      - spinMean J (fun v => u * φ v) x * spinMean J (fun v => u * φ v) y)
      (∑ z, φ z * (gibbsMean J (fun v => u * φ v) (fun σ => spin (σ x) * spin (σ y) * spin (σ z))
        - gibbsMean J (fun v => u * φ v) (fun σ => spin (σ x) * spin (σ y)) * spinMean J (fun v => u * φ v) z
        - gibbsMean J (fun v => u * φ v) (fun σ => spin (σ x) * spin (σ z)) * spinMean J (fun v => u * φ v) y
        - gibbsMean J (fun v => u * φ v) (fun σ => spin (σ y) * spin (σ z)) * spinMean J (fun v => u * φ v) x
        + 2 * spinMean J (fun v => u * φ v) x * spinMean J (fun v => u * φ v) y * spinMean J (fun v => u * φ v) z)) u := by
    intro u
    have h := (hasDerivAt_gibbsMean_direction J φ (fun σ => spin (σ x) * spin (σ y)) u).sub
      ((hasDerivAt_gibbsMean_direction J φ (fun σ => spin (σ x)) u).mul
        (hasDerivAt_gibbsMean_direction J φ (fun σ => spin (σ y)) u))
    refine h.congr_deriv ?_
    simp only [gibbsMean_mul_linearSpin, gibbsMean_linearSpin]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [spinMean]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu0 : 0 ≤ u := interior_subset (s := Set.Ici (0 : ℝ)) hu
  rw [(hd u).deriv]
  exact Finset.sum_nonpos fun z _ => mul_nonpos_of_nonneg_of_nonpos (hφ z)
    (GHS.third_cumulant_nonpos J hJ _ (fun v => mul_nonneg hu0 (hφ v)) x y z)

/-- In a nonnegative field the pair correlation is at most the one without a field plus the product of the two means. -/
theorem gibbsMean_pair_le (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) (x y : V) :
    gibbsMean J φ (fun σ => spin (σ x) * spin (σ y))
      ≤ gibbsMean J (fun _ => 0) (fun σ => spin (σ x) * spin (σ y)) + spinMean J φ x * spinMean J φ y := by
  have h := truncated_antitone J hJ φ hφ x y (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [one_mul, zero_mul, spinMean_zero_field, sub_zero] at h
  linarith

end Finite

/-! ### Cubes -/

variable {β : ℝ}

/-- The pair correlation of a free box is at most the one in a smaller box with plus spins outside. -/
theorem boxExpect_pair_le_plus (hβ : 0 ≤ β) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) {x y : Site} (hx : x ∈ Q) (hy : y ∈ Q) :
    boxExpect β Λ (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
      ≤ boxExpect β Q (boundaryField β Q fun _ => 1) fun σ => spin (σ x) * spin (σ y) := by
  have hdep : DependsOn (fun σ : Site → Bool => spin (σ x) * spin (σ y)) (Q : Set Site) := fun σ τ h => by
    simp only [h x hx, h y hy]
  rw [← gibbsMean_inside_eq β hQ, boxExpect]
  simp only [dependsOn_extend hQ hdep]
  refine gibbsMean_le_of_conditional (fun v : Λ => (v : Site) ∈ Q) _ (fun u v => coupling_comm β u v) _
    (fun ξ => spin (extend Q (fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩) x) * spin (extend Q (fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩) y)) _
    fun η => ?_
  have hF : (fun ξ : {v : Λ // (v : Site) ∈ Q} → Bool =>
      spin (extend Q (fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩) x) * spin (extend Q (fun q => ξ ⟨⟨q, hQ q.2⟩, q.2⟩) y))
      = spinProd (Pi.single ⟨⟨x, hQ hx⟩, hx⟩ 1 + Pi.single ⟨⟨y, hQ hy⟩, hy⟩ 1) := by
    funext ξ
    rw [spinProd_add, spinProd_single, spinProd_single]
    simp only [extend, hx, hy, dite_true]
  rw [hF]
  refine gibbsMean_spinProd_le_of_abs_le _ (fun u v => coupling_nonneg hβ _ _) _ _ (fun v => ?_) _
  rw [inducedField, zero_add]
  exact abs_exterior_le hβ Λ Q (v : Site) η

/-- The pair correlation with plus boundary is at most the free one plus the product of the means. -/
theorem boxExpect_plus_pair_le (hβ : 0 ≤ β) {Q : Finset Site} {x y : Site} (hx : x ∈ Q) (hy : y ∈ Q) :
    boxExpect β Q (boundaryField β Q fun _ => 1) (fun σ => spin (σ x) * spin (σ y))
      ≤ boxExpect β Q (fun _ => 0) (fun σ => spin (σ x) * spin (σ y))
        + boxMean β Q (boundaryField β Q fun _ => 1) x * boxMean β Q (boundaryField β Q fun _ => 1) y := by
  rw [boxMean_of_mem _ _ hx, boxMean_of_mem _ _ hy, boxExpect, boxExpect]
  simp only [extend, hx, hy, dite_true]
  exact gibbsMean_pair_le _ (fun u v => coupling_nonneg hβ _ _) _ (fun v => boundaryField_nonneg hβ _ _) _ _

/-- With plus boundary the mean at a site of the inner cube is at most the plus mean at half the distance. -/
theorem boxMean_cube_plus_le (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) {x : Site} (hx : x ∈ cube (R / 2)) :
    0 ≤ boxMean β (cube R) (boundaryField β (cube R) fun _ => 1) x ∧
      boxMean β (cube R) (boundaryField β (cube R) fun _ => 1) x ≤ plusMean β (R - R / 2) := by
  have hmem : x ∈ cube R := cube_mono (Nat.div_le_self R 2) hx
  constructor
  · have h := boxMean_mono hβ (cube R) (g := fun _ => 0) (k := boundaryField β (cube R) fun _ => 1)
      (fun y _ => boundaryField_nonneg hβ _ y) hmem
    rwa [boxMean_of_mem β (fun _ => 0) hmem, spinMean_zero_field] at h
  · have hsub : openCube x (R - R / 2) ⊆ openCube 0 R := fun y hy => mem_openCube.mpr fun i => by
      have h1 := abs_le.mp (mem_cube.mp hx i)
      have h2 := mem_openCube.mp hy i
      rw [Pi.zero_apply]
      constructor <;> omega
    refine (boxMean_le_plus hβ (by omega) (hsub.trans (openCube_subset_cube le_rfl)) _).trans_eq ?_
    refine boxExpect_congr_field β (fun y hy => ?_) _
    have hy' : x + y ∈ openCube 0 R := hsub (mem_openCube_shift.mpr (by rwa [add_sub_cancel_left]))
    rw [boundaryField_interior β le_rfl _ hy', zero_add]

/-- The pair correlation in infinite volume is at most the one in the free cube of radius `R` plus the square of a plus mean. -/
theorem stateCorr_le_boxCorr_add (hβ : 0 ≤ β) {R : ℕ} (hR : 1 ≤ R) {x y : Site} (hx : x ∈ cube (R / 2))
    (hy : y ∈ cube (R / 2)) : stateCorr β 2 ![x, y] ≤ boxCorr β (cube R) ![x, y] + plusMean β (R - R / 2) ^ 2 := by
  have hxR : x ∈ cube R := cube_mono (Nat.div_le_self R 2) hx
  have hyR : y ∈ cube R := cube_mono (Nat.div_le_self R 2) hy
  have hbox : ∀ n, boxCorr β (cube n) ![x, y] = boxExpect β (cube n) (fun _ => 0) fun σ => spin (σ x) * spin (σ y) := fun n => by
    simp only [boxCorr, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  refine le_of_tendsto (tendsto_boxCorr hβ ![x, y]) ((eventually_ge_atTop R).mono fun n hn => ?_)
  rw [hbox, hbox]
  obtain ⟨hx0, hx1⟩ := boxMean_cube_plus_le hβ hR hx
  obtain ⟨hy0, hy1⟩ := boxMean_cube_plus_le hβ hR hy
  have h1 := boxExpect_pair_le_plus hβ (cube_mono hn) hxR hyR
  have h2 := boxExpect_plus_pair_le hβ hxR hyR
  have h3 := mul_le_mul hx1 hy1 hy0 (hx0.trans hx1)
  rw [← sq] at h3
  linarith

end CriticalGlauber.Ising
