-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Scales

/-! # Theorem 4.1: the spectral gap in a cube with free boundary is at most a constant times `R⁻²` -/

@[expose] public section

namespace CriticalGlauber

open Finset

/-- Neighbours in `ℤ³`. -/
def LatticeAdj (x y : Site) : Prop := ∃ i : Fin 3, y = x + unitVec i ∨ x = y + unitVec i

theorem LatticeAdj.symm {x y : Site} (h : LatticeAdj x y) : LatticeAdj y x := h.imp fun _ h => h.symm

theorem step_ne_zero (i : Fin 3) : unitVec i ≠ 0 := fun h => by
  have := congrFun h i
  simp [unitVec] at this

theorem latticeAdj_irrefl (x : Site) : ¬ LatticeAdj x x := by
  rintro ⟨i, h | h⟩ <;> exact step_ne_zero i (by simpa using h)

theorem latticeAdj_card (Λ : Finset Site) (x : Site) [DecidablePred (LatticeAdj x)] : (Λ.filter (LatticeAdj x)).card ≤ 6 := by
  classical
  have h : Λ.filter (LatticeAdj x) ⊆ (univ.image fun i : Fin 3 => x + unitVec i) ∪ univ.image fun i : Fin 3 => x - unitVec i := by
    intro y hy
    obtain ⟨i, h | h⟩ := (mem_filter.mp hy).2
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, by rw [h, add_sub_cancel_right]⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

theorem isingMeasure_localAt (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool) :
    LocalAt (isingMeasure Λ J h η) LatticeAdj := by
  classical
  refine localAt_of_terms (h4_partition_pos Λ J h η) (fun _ => rfl) (regionTerms Λ) (regionTerm Λ J h η) (regionEnds Λ)
    (isingEnergy_eq J h η) (fun b _ => regionTerm_dependsOn J h η b) ?_
  rintro ⟨o, z⟩ _ x hx y hy
  cases o with
  | none =>
    simp only [regionEnds, mem_inter, mem_singleton] at hx hy
    exact ⟨hy.2, .inl (by rw [hy.1, hx.1])⟩
  | some i =>
    simp only [regionEnds, mem_inter, mem_insert, mem_singleton] at hx hy
    refine ⟨hy.2, ?_⟩
    rcases hx.1 with rfl | rfl <;> rcases hy.1 with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨i, .inl rfl⟩
    · exact .inr ⟨i, .inr rfl⟩
    · exact .inl rfl

theorem free_flip (β : ℝ) (Λ : Finset Site) : FlipInvariant (freeMeasure β Λ) := by
  intro σ
  have h : isingEnergy Λ (inside β Λ) (fun _ => 0) (fun _ => true) (fun x => !σ x) =
      isingEnergy Λ (inside β Λ) (fun _ => 0) (fun _ => true) σ := by
    unfold isingEnergy
    congr 1
    · refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ Λ ∧ x + unitVec i ∈ Λ
      · simp only [extend, hx.1, hx.2, dite_true, spin_not]
        ring
      · simp only [inside, hx, if_false, zero_mul]
    · simp
  unfold freeMeasure isingMeasure isingWeight
  rw [h]

/-- The two colours of `ℤ³`. -/
def parity (x : Site) : Fin 2 := if (x 0 + x 1 + x 2) % 2 = 0 then 0 else 1

theorem unitVec_sum (x : Site) (i : Fin 3) : (x + unitVec i) 0 + (x + unitVec i) 1 + (x + unitVec i) 2 = x 0 + x 1 + x 2 + 1 := by
  fin_cases i <;> simp [unitVec] <;> ring

theorem parity_step (x : Site) (i : Fin 3) : parity x ≠ parity (x + unitVec i) := by
  unfold parity
  rw [unitVec_sum]
  split_ifs with h1 h2 h2
  · omega
  · decide
  · decide
  · omega

theorem parity_ne {x y : Site} (h : LatticeAdj x y) : parity x ≠ parity y := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact parity_step x i
  · exact (parity_step y i).symm

theorem unitVec_zero_le (i : Fin 3) : 0 ≤ unitVec i 0 ∧ unitVec i 0 ≤ 1 := by
  fin_cases i <;> simp [unitVec]

theorem torusBox_subset_cube {m r : ℕ} (h : m ≤ r) {x : Site} (hx : x ∈ torusBox m) : x ∈ cube r := mem_cube.mpr fun i => by
  have := mem_torusBox.mp hx i
  constructor <;> omega

theorem far_mem_cube {m r : ℕ} (h : 4 * m ≤ r) {x : Site} (hx : x ∈ torusBox m) : x + far m ∈ cube r := mem_cube.mpr fun i => by
  have := mem_torusBox.mp hx i
  rw [Pi.add_apply]
  by_cases hi : i = 0
  · subst hi
    rw [far_zero]
    constructor <;> omega
  · rw [far_ne hi]
    constructor <;> omega

theorem freeMeasure_pos (β : ℝ) (Λ : Finset Site) (σ : Config Λ) : 0 < freeMeasure β Λ σ := h4_isingMeasure_pos _ _ _ σ

theorem freeMeasure_sum (β : ℝ) (Λ : Finset Site) : ∑ σ, freeMeasure β Λ σ = 1 := h4_isingMeasure_sum Λ _ _ _

/-- **Theorem 4.1.** -/
theorem thm_4_1_proof {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    0 < criticalCoupling ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → spectralGap (freeMeasure criticalCoupling (cube R)) ≤ C / (R : ℝ) ^ 2 := by
  classical
  refine ⟨criticalCoupling_pos hratio, ?_⟩
  obtain ⟨C₃, hfree⟩ := pairCorr_sub_free_le ⟨p, q, hratio⟩ hplus
  obtain ⟨c₀, N, hc₀, hN8, hscale⟩ := exists_scale_bounds hpair hratio C₃
  set B := 37 * Real.log (2 / (c₀ / 1)) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B * ((4 * N : ℕ) : ℝ) ^ 2 + ((2 * N : ℕ) : ℝ) ^ 2, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [add_div]
  by_cases hsmall : R < 2 * N
  · have h1 : spectralGap (freeMeasure criticalCoupling (cube R)) ≤ 1 :=
      spectralGap_le_one (freeMeasure_pos _ _) (freeMeasure_sum _ _) (free_flip _ _) (z := 0) (mem_cube.mpr fun i => by simp)
    have h2 : 1 ≤ ((2 * N : ℕ) : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hR0.le (by exact_mod_cast hsmall.le) 2
    have h3 : 0 ≤ B * ((4 * N : ℕ) : ℝ) ^ 2 / (R : ℝ) ^ 2 := by positivity
    linarith
  push Not at hsmall
  set m := R / N with hm
  have hm2 : 2 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr hsmall
  have hNm : N * m ≤ R := Nat.mul_div_le R N
  have hRm : R < N * (m + 1) := by
    have := Nat.lt_div_mul_add (a := R) (b := N) (by omega)
    rw [← hm] at this
    linarith
  have h8 : 8 * m ≤ R := le_trans (Nat.mul_le_mul_right m hN8) hNm
  have hk : 1 ≤ m / 2 := by omega
  have hkR : R ≤ 4 * N * (m / 2) := by
    have h1 : m + 1 ≤ 4 * (m / 2) := by omega
    calc R ≤ N * (m + 1) := hRm.le
      _ ≤ N * (4 * (m / 2)) := Nat.mul_le_mul_left N h1
      _ = 4 * N * (m / 2) := by ring
  have hupper : ∀ w : Site, (∀ x ∈ torusBox m, x + w ∈ cube (R / 2)) →
      (expect (freeMeasure criticalCoupling (cube R)) fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤
        1 * cubeAverage m * (m : ℝ) ^ 6 := fun w hw => by
    rw [one_mul]
    exact second_moment_le (by omega) w fun x hx y hy => (hfree R hR _ (hw x hx) _ (hw y hy)).1
  have hA0 : ∀ x ∈ torusBox m, x ∈ cube (R / 2) := fun x hx => torusBox_subset_cube (by omega) hx
  have hB1 : ∀ x ∈ torusBox m, x + far m ∈ cube (R / 2) := fun x hx => far_mem_cube (by omega) hx
  have key := gap_of_pair (freeMeasure_pos criticalCoupling (cube R)) (freeMeasure_sum _ _) (free_flip _ _) LatticeAdj
    (fun _ _ => LatticeAdj.symm) latticeAdj_irrefl (isingMeasure_localAt _ _ _ _) (fun x _ => latticeAdj_card _ x) parity
    (fun x _ y _ h => parity_ne h) (fun x => x 0 - (m - 1)) (fun x _ y _ h => ?_) (m := m) (by omega) (w := far m)
    (fun x hx => ⟨torusBox_subset_cube (by omega) hx, ?_⟩) (fun x hx => ⟨far_mem_cube (by omega) hx, ?_⟩)
    (averages_pos hratio (by omega : 1 ≤ m)) hc₀ one_pos
    (fun x hx y hy => (hscale m R (by omega) hNm x hx y hy).trans (hfree R hR _ (hA0 x hx) _ (hB1 y hy)).2)
    (by simpa using hupper 0 (by simpa using hA0)) (hupper (far m) hB1) hk (by omega)
  · have h1 := gap_rate hB0 hk hR hkR key
    have h2 : 0 ≤ ((2 * N : ℕ) : ℝ) ^ 2 / (R : ℝ) ^ 2 := by positivity
    linarith
  · obtain ⟨i, rfl | rfl⟩ := h
    · have := unitVec_zero_le i
      simp only [Pi.add_apply]
      rw [abs_le]
      constructor <;> omega
    · have := unitVec_zero_le i
      simp only [Pi.add_apply]
      rw [abs_le]
      constructor <;> omega
  · have := mem_torusBox.mp hx 0
    omega
  · have := mem_torusBox.mp hx 0
    simp only [Pi.add_apply, far_zero]
    omega

end CriticalGlauber
