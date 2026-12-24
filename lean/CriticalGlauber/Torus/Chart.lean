-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Torus.Law

/-!
# Charts of the periodic box

A finite set `S ⊆ ℤ³` in a cube of radius `m` with `2 (m + 1) < L` is a chart of its image in `𝕋_L`.  The law of the spins in the image, given
all other spins of the torus, is the Ising law on `S` with the periodic couplings and fields and with the periodic boundary condition.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {L : ℕ}

/-- The sites at maximum distance at most `m` from `x₀`. -/
def ball (x₀ : Site) (m : ℤ) : Finset Site := Fintype.piFinset fun i => Finset.Icc (x₀ i - m) (x₀ i + m)

theorem mem_ball {x₀ z : Site} {m : ℤ} : z ∈ ball x₀ m ↔ ∀ i, |z i - x₀ i| ≤ m := by
  rw [ball, Fintype.mem_piFinset]
  exact forall_congr' fun i => by rw [mem_Icc, abs_le]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem ball_mono {x₀ : Site} {m n : ℤ} (h : m ≤ n) : ball x₀ m ⊆ ball x₀ n := fun _ hz =>
  mem_ball.mpr fun i => (mem_ball.mp hz i).trans h

theorem wrap_wrap (x : Site) : wrap L (wrap L x) = wrap L x := funext fun i => Int.emod_emod_of_dvd _ (dvd_refl _)

theorem wrap_wrap_add (x y : Site) : wrap L (wrap L x + y) = wrap L (x + y) := funext fun i => by
  simp only [wrap, Pi.add_apply, Int.emod_add_emod]

theorem wrap_sub_emod (x y : Site) (i : Fin 3) : (wrap L x i - wrap L y i) % (L : ℤ) = (x i - y i) % L := by
  simp only [wrap, ← Int.sub_emod]

theorem periodic_wrap (hL : 1 ≤ L) (σ : Config (torusBox L)) (x : Site) : periodic L σ (wrap L x) = periodic L σ x := by
  rw [periodic_eq hL, periodic_eq hL]
  congr 1
  exact Subtype.ext (wrap_wrap x)

theorem periodic_wrap_add (hL : 1 ≤ L) (σ : Config (torusBox L)) (x y : Site) :
    periodic L σ (wrap L x + y) = periodic L σ (x + y) := by
  rw [← periodic_wrap hL, wrap_wrap_add, periodic_wrap hL]

theorem wrap_injOn {x₀ : Site} {m : ℤ} (hm : 2 * m < L) : Set.InjOn (wrap L) (ball x₀ m) := fun x hx y hy h => funext fun i => by
  have h1 := mem_ball.mp hx i
  have h2 := mem_ball.mp hy i
  have h0 := abs_nonneg (x i - x₀ i)
  have h3 : (x i - y i) % (L : ℤ) = 0 := by rw [← wrap_sub_emod, h, sub_self, Int.zero_emod]
  rw [abs_le] at h1 h2
  rw [emod_small (by omega) (by omega) (by omega)] at h3
  split_ifs at h3 <;> omega

variable {S : Finset Site} {x₀ : Site} {m : ℤ}

/-- The chart as a bijection. -/
def chartEquiv (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) :
    S ≃ (torusBox L ∩ S.image (wrap L) : Finset Site) :=
  Equiv.ofBijective (fun z => ⟨wrap L z, mem_inter.mpr ⟨wrap_mem hL z, mem_image_of_mem _ z.property⟩⟩) <| by
    refine ⟨fun z z' h => Subtype.ext (wrap_injOn (L := L) (m := m) (by omega) (hS z.property) (hS z'.property) (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_inter.mp hy).2
    exact ⟨⟨z, hz⟩, rfl⟩

/-- The configuration that is `θ` in the chart and `τ` elsewhere. -/
def chartGlue (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) (τ : Config (torusBox L)) (θ : Config S) : Config (torusBox L) :=
  h4_glue (S.image (wrap L)) τ fun y => θ ((chartEquiv hL hS hm).symm y)

theorem periodic_chartGlue (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) (τ : Config (torusBox L)) (θ : Config S) {z : Site}
    (hz : z ∈ ball x₀ (m + 1)) : periodic L (chartGlue hL hS hm τ θ) z = extend θ (periodic L τ) z := by
  rw [periodic_eq hL]
  by_cases hzS : z ∈ S
  · have h1 : wrap L z ∈ S.image (wrap L) := mem_image_of_mem _ hzS
    have h2 : (chartEquiv hL hS hm).symm ⟨wrap L z, mem_inter.mpr ⟨wrap_mem hL z, h1⟩⟩ = ⟨z, hzS⟩ := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [chartGlue, h4_glue, h1, dite_true, h2, extend, hzS]
  · have h1 : wrap L z ∉ S.image (wrap L) := fun h => by
      obtain ⟨z', hz', h'⟩ := mem_image.mp h
      exact hzS ((wrap_injOn (L := L) hm (ball_mono (by omega) (hS hz')) hz h') ▸ hz')
    simp only [chartGlue, h4_glue, h1, dite_false, extend, hzS]
    rw [periodic_eq hL]

theorem edgeBases_subset_ball (hS : S ⊆ ball x₀ m) (i : Fin 3) : edgeBases S i ⊆ ball x₀ (m + 1) := fun z hz => by
  rcases mem_union.mp hz with h | h
  · exact ball_mono (by omega) (hS h)
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    refine mem_ball.mpr fun j => ?_
    have h1 := abs_le.mp (mem_ball.mp (hS hy) j)
    have h2 : 0 ≤ unitVec i j ∧ unitVec i j ≤ 1 := by
      by_cases h : j = i <;> simp [unitVec, h]
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith

theorem step_mem_ball (hS : S ⊆ ball x₀ m) {i : Fin 3} {z : Site} (hz : z ∈ edgeBases S i) : z + unitVec i ∈ ball x₀ (m + 1) := by
  rcases mem_union.mp hz with h | h
  · refine mem_ball.mpr fun j => ?_
    have h1 := abs_le.mp (mem_ball.mp (hS h) j)
    have h2 : 0 ≤ unitVec i j ∧ unitVec i j ≤ 1 := by
      by_cases h : j = i <;> simp [unitVec, h]
    rw [Pi.add_apply, abs_le]
    constructor <;> linarith
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    rw [sub_add_cancel]
    exact ball_mono (by omega) (hS hy)

/-- The energy of the torus changes in a chart as the energy of the chart. -/
theorem torusEnergy_chartGlue (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) (J : Couplings) (h : Site → ℝ)
    (τ : Config (torusBox L)) (θ θ' : Config S) :
    torusEnergy L J h (chartGlue hL hS hm τ θ) - torusEnergy L J h (chartGlue hL hS hm τ θ') =
      isingEnergy S (fun x => J (wrap L x)) (fun x => h (wrap L x)) (periodic L τ) θ -
        isingEnergy S (fun x => J (wrap L x)) (fun x => h (wrap L x)) (periodic L τ) θ' := by
  have hout : ∀ (θ : Config S) (x : Site), wrap L x ∉ S.image (wrap L) → periodic L (chartGlue hL hS hm τ θ) x = periodic L τ x :=
    fun θ x hx => by
      rw [periodic_eq hL, periodic_eq hL]
      simp only [chartGlue, h4_glue, hx, dite_false]
  have hbond : ∀ i : Fin 3, ∑ x ∈ torusBox L, (J x i * spin (periodic L (chartGlue hL hS hm τ θ) x) *
        spin (periodic L (chartGlue hL hS hm τ θ) (x + unitVec i)) - J x i * spin (periodic L (chartGlue hL hS hm τ θ') x) *
        spin (periodic L (chartGlue hL hS hm τ θ') (x + unitVec i))) =
      ∑ z ∈ edgeBases S i, (J (wrap L z) i * spin (extend θ (periodic L τ) z) * spin (extend θ (periodic L τ) (z + unitVec i)) -
        J (wrap L z) i * spin (extend θ' (periodic L τ) z) * spin (extend θ' (periodic L τ) (z + unitVec i))) := fun i => by
    have hsub : (edgeBases S i).image (wrap L) ⊆ torusBox L := fun y hy => by
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      exact wrap_mem hL z
    rw [← sum_subset hsub fun x hx hx' => ?_, sum_image fun z hz z' hz' h => wrap_injOn (L := L) hm (edgeBases_subset_ball hS i hz)
      (edgeBases_subset_ball hS i hz') h]
    · refine sum_congr rfl fun z hz => ?_
      rw [periodic_wrap hL, periodic_wrap hL, periodic_wrap_add hL, periodic_wrap_add hL,
        periodic_chartGlue hL hS hm τ θ (edgeBases_subset_ball hS i hz), periodic_chartGlue hL hS hm τ θ' (edgeBases_subset_ball hS i hz),
        periodic_chartGlue hL hS hm τ θ (step_mem_ball hS hz), periodic_chartGlue hL hS hm τ θ' (step_mem_ball hS hz)]
    · have h1 : wrap L x ∉ S.image (wrap L) := fun hh => hx' (by
        rw [wrap_of_mem hx] at hh
        obtain ⟨z, hz, h⟩ := mem_image.mp hh
        exact mem_image.mpr ⟨z, mem_union_left _ hz, h⟩)
      have h2 : wrap L (x + unitVec i) ∉ S.image (wrap L) := fun hh => hx' (by
        obtain ⟨z, hz, h⟩ := mem_image.mp hh
        refine mem_image.mpr ⟨z - unitVec i, mem_union_right _ (mem_image.mpr ⟨z, hz, rfl⟩), ?_⟩
        rw [sub_eq_add_neg, ← wrap_wrap_add, h, wrap_wrap_add, add_neg_cancel_right, wrap_of_mem hx])
      rw [hout θ x h1, hout θ' x h1, hout θ _ h2, hout θ' _ h2, sub_self]
  have hfield : ∑ x ∈ torusBox L, (h x * spin (periodic L (chartGlue hL hS hm τ θ) x) -
        h x * spin (periodic L (chartGlue hL hS hm τ θ') x)) =
      ∑ z ∈ S, (h (wrap L z) * spin (extend θ (periodic L τ) z) - h (wrap L z) * spin (extend θ' (periodic L τ) z)) := by
    have hsub : S.image (wrap L) ⊆ torusBox L := fun y hy => by
      obtain ⟨z, _, rfl⟩ := mem_image.mp hy
      exact wrap_mem hL z
    rw [← sum_subset hsub fun x hx hx' => ?_, sum_image fun z hz z' hz' h => wrap_injOn (L := L) (m := m) (by omega) (hS hz) (hS hz') h]
    · refine sum_congr rfl fun z hz => ?_
      rw [periodic_wrap hL, periodic_wrap hL, periodic_chartGlue hL hS hm τ θ (ball_mono (by omega) (hS hz)),
        periodic_chartGlue hL hS hm τ θ' (ball_mono (by omega) (hS hz))]
    · have h1 : wrap L x ∉ S.image (wrap L) := by rwa [wrap_of_mem hx]
      rw [hout θ x h1, hout θ' x h1, sub_self]
  unfold torusEnergy isingEnergy
  have e1 := sum_congr (rfl : (univ : Finset (Fin 3)) = univ) fun i _ => hbond i
  simp only [sum_sub_distrib] at e1 hfield
  linarith

/-- The law in a chart, given the other spins of the torus. -/
theorem condLaw_chart (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) (J : Couplings) (h : Site → ℝ)
    (τ : Config (torusBox L)) (θ : Config S) :
    condLaw (torusMeasure L J h) (S.image (wrap L)) τ (fun y => θ ((chartEquiv hL hS hm).symm y)) =
      isingMeasure S (fun x => J (wrap L x)) (fun x => h (wrap L x)) (periodic L τ) θ := by
  set J' : Couplings := fun x => J (wrap L x)
  set h' : Site → ℝ := fun x => h (wrap L x)
  set θ₀ : Config S := fun _ => true
  set c := Real.exp (torusEnergy L J h (chartGlue hL hS hm τ θ₀) - isingEnergy S J' h' (periodic L τ) θ₀) /
    ∑ τ, Real.exp (torusEnergy L J h τ) with hc
  have hcpos : 0 < c := div_pos (Real.exp_pos _) (torusPartition_pos J h)
  have hw : ∀ θ : Config S, torusMeasure L J h (chartGlue hL hS hm τ θ) = c * isingWeight S J' h' (periodic L τ) θ := fun θ => by
    rw [hc, torusMeasure, isingWeight, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    have := torusEnergy_chartGlue hL hS hm J h τ θ θ₀
    linarith
  have hsum : ∑ ρ ∈ fiber (S.image (wrap L)) τ, torusMeasure L J h ρ = c * ∑ θ, isingWeight S J' h' (periodic L τ) θ := by
    rw [fiber_sum_glue, mul_sum, ← ((chartEquiv hL hS hm).arrowCongr (Equiv.refl Bool)).sum_comp]
    exact sum_congr rfl fun θ _ => hw θ
  rw [condLaw_eq, hsum]
  change torusMeasure L J h (chartGlue hL hS hm τ θ) / _ = _
  rw [hw, isingMeasure, mul_div_mul_left _ _ hcpos.ne']

/-- The conditional probability of an assignment of `P` in the chart. -/
theorem condMass_chart (hL : 1 ≤ L) (hS : S ⊆ ball x₀ m) (hm : 2 * (m + 1) < L) (J : Couplings) (h : Site → ℝ)
    (τ σ : Config (torusBox L)) {P : Finset Site} (hP : P ⊆ S.image (wrap L)) :
    condMass (torusMeasure L J h) (S.image (wrap L)) τ P σ =
      marginalProb (isingMeasure S (fun x => J (wrap L x)) (fun x => h (wrap L x)) (periodic L τ)) (S.filter fun z => wrap L z ∈ P)
        (periodic L σ) := by
  classical
  have h1 : condMass (torusMeasure L J h) (S.image (wrap L)) τ P σ =
      ∑ ρ, if ρ ∈ agree P σ then condMeasure (torusMeasure L J h) (S.image (wrap L)) τ ρ else 0 := by
    rw [condMass, sum_ite_mem, univ_inter]
  rw [h1, h4_sum_fiber (S.image (wrap L)) τ _ fun ρ hρ => by rw [h4_condMeasure_zero _ _ _ _ hρ, ite_self],
    ← ((chartEquiv hL hS hm).arrowCongr (Equiv.refl Bool)).sum_comp, marginalProb, sum_filter]
  refine sum_congr rfl fun θ _ => ?_
  refine if_congr ?_ (condLaw_chart hL hS hm J h τ θ) rfl
  change chartGlue hL hS hm τ θ ∈ agree P σ ↔ _
  rw [mem_agree]
  constructor
  · intro hh z hz
    have h2 := hh ⟨wrap L z, wrap_mem hL z⟩ (mem_filter.mp hz).2
    rw [← periodic_eq hL (chartGlue hL hS hm τ θ) z, ← periodic_eq hL σ z,
      periodic_chartGlue hL hS hm τ θ (ball_mono (by omega) (hS z.property))] at h2
    simpa [extend, z.property] using h2
  · intro hh y hy
    obtain ⟨z, hz, hzy⟩ := mem_image.mp (hP hy)
    have h2 := hh ⟨z, hz⟩ (mem_filter.mpr ⟨hz, hzy ▸ hy⟩)
    have h3 : y = ⟨wrap L z, wrap_mem hL z⟩ := Subtype.ext hzy.symm
    rw [h3, ← periodic_eq hL (chartGlue hL hS hm τ θ) z, ← periodic_eq hL σ z,
      periodic_chartGlue hL hS hm τ θ (ball_mono (by omega) (hS hz))]
    simpa [extend, hz] using h2

end

end CriticalGlauber
