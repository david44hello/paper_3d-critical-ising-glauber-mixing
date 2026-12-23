-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.TorusCompare

/-! # Corollary 4.6: the spectral gap in the periodic box is at most a constant times `L⁻²` -/

@[expose] public section

namespace CriticalGlauber

open Finset

variable {L : ℕ}

/-! ### Neighbours in the periodic box -/

theorem torusAdj_cases {x y : Site} (hx : x ∈ torusBox L) (hy : y ∈ torusBox L) (h : TorusAdj L x y) :
    ∃ i, (∀ j, j ≠ i → y j = x j) ∧
      (y i = x i + 1 ∨ x i = y i + 1 ∨ (y i = 0 ∧ x i = L - 1) ∨ (x i = 0 ∧ y i = L - 1)) := by
  have hL : 1 ≤ L := by have := mem_torusBox.mp hx 0; omega
  have hone : ∀ {x y : Site} (_ : x ∈ torusBox L) (_ : y ∈ torusBox L) (i : Fin 3), (y i - x i - 1) % (L : ℤ) = 0 →
      y i = x i + 1 ∨ (y i = 0 ∧ x i = L - 1) := fun {x y} hx hy i h => by
    have h1 := mem_torusBox.mp hx i
    have h2 := mem_torusBox.mp hy i
    rw [emod_small hL (by omega) (by omega)] at h
    split_ifs at h <;> omega
  have hzero : ∀ i, (y i - x i) % (L : ℤ) = 0 → y i = x i := fun i h => by
    have h1 := mem_torusBox.mp hx i
    have h2 := mem_torusBox.mp hy i
    rw [emod_small hL (by omega) (by omega)] at h
    split_ifs at h <;> omega
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i, fun j hj => hzero j (h1 j hj), ?_⟩
  rcases h2 with h2 | h2
  · rcases hone hx hy i h2 with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · have h3 : (x i - y i - 1) % (L : ℤ) = 0 := by
      rw [show x i - y i - 1 = -(y i - x i + 1) by ring]
      exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h2))
    rcases hone hy hx i h3 with h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

theorem torusAdj_irrefl (hL : 2 ≤ L) (x : Site) : ¬ TorusAdj L x x := by
  rintro ⟨i, _, h | h⟩
  · rw [sub_self, zero_sub] at h
    have := Int.le_of_dvd one_pos (by simpa using Int.dvd_of_emod_eq_zero h : (L : ℤ) ∣ 1)
    omega
  · rw [sub_self, zero_add] at h
    have := Int.le_of_dvd one_pos (Int.dvd_of_emod_eq_zero h)
    omega

theorem torusAdj_card (x : Site) [DecidablePred (TorusAdj L x)] : ((torusBox L).filter (TorusAdj L x)).card ≤ 6 := by
  classical
  have h : (torusBox L).filter (TorusAdj L x) ⊆
      (univ.image fun i : Fin 3 => wrap L (x + unitVec i)) ∪ univ.image fun i : Fin 3 => wrap L (x - unitVec i) := by
    intro y hy
    obtain ⟨hyL, i, h1, h2⟩ := mem_filter.mp hy
    have hy' : ∀ z : Site, (∀ j, (y j - z j) % (L : ℤ) = 0) → wrap L z = y := fun z hz => by
      rw [← wrap_of_mem hyL]
      exact funext fun j => (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (hz j)).symm
    rcases h2 with h2 | h2
    · refine mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hy' _ fun j => ?_⟩)
      by_cases hj : j = i
      · subst hj
        simpa [unitVec, sub_sub] using h2
      · simpa [unitVec, hj] using h1 j hj
    · refine mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hy' _ fun j => ?_⟩)
      by_cases hj : j = i
      · subst hj
        rw [show y j - (x - unitVec j) j = y j - x j + 1 by simp [unitVec]; ring]
        exact h2
      · simpa [unitVec, hj] using h1 j hj
  exact (card_le_card h).trans ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))

theorem torus_localAt (hL : 1 ≤ L) (J : Couplings) (h : Site → ℝ) : LocalAt (torusMeasure L J h) (TorusAdj L) := by
  classical
  refine localAt_of_terms (torusPartition_pos J h) (fun _ => rfl) (torusTerms L) (torusTerm L J h) (torusEnds L)
    (torusEnergy_eq J h) (fun b _ => torusTerm_dependsOn hL J h b) ?_
  rintro ⟨o, z⟩ _ x hx y hy
  cases o with
  | none =>
    simp only [torusEnds, mem_singleton] at hx hy
    exact ⟨hy ▸ wrap_mem hL z, .inl (by rw [hy, hx])⟩
  | some i =>
    simp only [torusEnds, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨wrap_mem hL _, .inl rfl⟩
    · exact ⟨wrap_mem hL _, .inr (torusAdj_unit z i)⟩
    · exact ⟨wrap_mem hL _, .inr (torusAdj_unit z i).symm⟩
    · exact ⟨wrap_mem hL _, .inl rfl⟩

theorem torus_flip (hL : 1 ≤ L) (J : Couplings) : FlipInvariant (torusMeasure L J fun _ => 0) := by
  intro σ
  have h : torusEnergy L J (fun _ => 0) (fun x => !σ x) = torusEnergy L J (fun _ => 0) σ := by
    unfold torusEnergy
    simp only [periodic_eq hL, spin_not, zero_mul, sum_const_zero, add_zero]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
  unfold torusMeasure
  rw [h]

theorem torus_gap_le_one (hL : 1 ≤ L) (J : Couplings) : spectralGap (torusMeasure L J fun _ => 0) ≤ 1 :=
  spectralGap_le_one (torusMeasure_pos _ _) (torusMeasure_sum _ _) (torus_flip hL J) (z := 0)
    (mem_torusBox.mpr fun i => ⟨le_rfl, by change (0 : ℤ) < L; omega⟩)

/-! ### A colouring and a height function -/

/-- The colour of one coordinate: the last layer has its own colour. -/
def coordColour (L : ℕ) (c : ℤ) : Fin 3 := if c = L - 1 then 2 else if c % 2 = 0 then 0 else 1

def torusColour (L : ℕ) (x : Site) : Fin (3 ^ 3) := finFunctionFinEquiv fun i => coordColour L (x i)

theorem coordColour_ne (hL : 2 ≤ L) {c d : ℤ} (hc : 0 ≤ c ∧ c < L) (hd : 0 ≤ d ∧ d < L)
    (h : d = c + 1 ∨ c = d + 1 ∨ (d = 0 ∧ c = L - 1) ∨ (c = 0 ∧ d = L - 1)) : coordColour L c ≠ coordColour L d := by
  unfold coordColour
  split_ifs <;> first | decide | (exfalso; omega)

theorem torusColour_ne (hL : 2 ≤ L) {x y : Site} (hx : x ∈ torusBox L) (hy : y ∈ torusBox L) (h : TorusAdj L x y) :
    torusColour L x ≠ torusColour L y := fun he => by
  obtain ⟨i, _, h2⟩ := torusAdj_cases hx hy h
  exact coordColour_ne hL (mem_torusBox.mp hx i) (mem_torusBox.mp hy i) h2 (congrFun (finFunctionFinEquiv.injective he) i)

/-- The distance of the first coordinate from `0` in the circle. -/
def foldHeight (L : ℕ) (x : Site) : ℤ := if 2 * x 0 ≤ L then x 0 else L - x 0

theorem foldHeight_step {x y : Site} (hx : x ∈ torusBox L) (hy : y ∈ torusBox L) (h : TorusAdj L x y) :
    |foldHeight L x - foldHeight L y| ≤ 1 := by
  obtain ⟨i, h1, h2⟩ := torusAdj_cases hx hy h
  have hx0 := mem_torusBox.mp hx 0
  have hy0 := mem_torusBox.mp hy 0
  rw [abs_le]
  unfold foldHeight
  by_cases hi : i = 0
  · subst hi
    split_ifs <;> omega
  · rw [h1 0 (Ne.symm hi)]
    split_ifs <;> omega

theorem far_mem_torusBox {m : ℕ} (h : 4 * m ≤ L) {x : Site} (hx : x ∈ torusBox m) : x + far m ∈ torusBox L := mem_torusBox.mpr fun i => by
  have := mem_torusBox.mp hx i
  rw [Pi.add_apply]
  by_cases hi : i = 0
  · subst hi
    rw [far_zero]
    constructor <;> omega
  · rw [far_ne hi]
    constructor <;> omega

theorem siteSpin_torus (hL : 1 ≤ L) {x : Site} (hx : x ∈ torusBox L) (σ : Config (torusBox L)) :
    siteSpin x σ = spin (periodic L σ x) := by
  rw [periodic_of_mem hL σ ⟨x, hx⟩]
  simp only [siteSpin, extend, hx, dite_true]

/-- The second moment of the spins in a cube of side `m` in the middle of the chart. -/
theorem torus_second_moment_le (hL : 1 ≤ L) {β K : ℝ} (hβ : 0 ≤ β) {n m : ℕ} (hn : 2 * ((n : ℤ) + 1) < L) (hm : 1 ≤ m)
    (hmn : 5 * m ≤ n + 1) {w : Site} (hw : w = 0 ∨ w = far m) (hK : DecouplingUpTo β 1 1 m K) :
    (expect (torusMeasure L (uniform β) fun _ => 0) fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤
      Real.exp K * expect (freeMeasure β (cube (n + 1))) fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2 := by
  classical
  set P := (torusBox m).image fun x => x + w with hP
  have hPmem : ∀ x ∈ P, ∀ i, 0 ≤ x i - w i ∧ x i - w i < m := fun x hx i => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    simpa using mem_torusBox.mp hy i
  have hwi : ∀ i, 0 ≤ w i ∧ w i ≤ 3 * m := fun i => by
    rcases hw with rfl | rfl
    · simp
    · by_cases hi : i = 0
      · subst hi
        rw [far_zero]
        constructor <;> omega
      · rw [far_ne hi]
        constructor <;> omega
  have hPL : P ⊆ torusBox L := fun x hx => mem_torusBox.mpr fun i => by
    have h1 := hPmem x hx i
    have h2 := hwi i
    constructor <;> omega
  have hPS : P ⊆ cube (n + 1) := fun x hx => mem_cube.mpr fun i => by
    have h1 := hPmem x hx i
    have h2 := hwi i
    push_cast
    constructor <;> omega
  refine expect_le_of_marginal hPL hPS _ _
    (torus_marginal_le hL hβ hn hm hPL (fun x hx y hy => supDist_le_iff.mpr fun i => ?_) (fun x hx i => ?_) hK)
    (F := fun ξ => (∑ x ∈ torusBox m, spin (ξ (x + w))) ^ 2) (fun ξ ξ' h => ?_) fun ξ => sq_nonneg _
  · have h1 := hPmem x hx i
    have h2 := hPmem y hy i
    rw [abs_le]
    constructor <;> omega
  · have h1 := hPmem x hx i
    have h2 := hwi i
    rw [abs_of_nonneg (by omega)]
    omega
  · simp only
    congr 1
    exact sum_congr rfl fun x hx => by rw [h (x + w) (mem_coe.mpr (mem_image_of_mem _ hx))]

/-- **Corollary 4.6.** -/
theorem cor_4_6_proof {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
    (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, (∀ L : ℕ, 1 ≤ L →
        spectralGap (torusMeasure L (uniform criticalCoupling) fun _ => 0) ≤ C / (L : ℝ) ^ 2) ∧
      spectralGap (torusMeasure 2 (fun x i => if x i = 0 then criticalCoupling else 0) fun _ => 0) ≤ C / 2 ^ 2 := by
  classical
  obtain ⟨C₃, hfree⟩ := pairCorr_sub_free_le ⟨p, q, hratio⟩ hplus
  obtain ⟨c₀, N, hc₀, hN8, hscale⟩ := exists_scale_bounds hpair hratio C₃
  obtain ⟨K, hK⟩ := hodds 1 1 one_pos le_rfl
  have hβ := criticalCoupling_nonneg
  set B := 37 * Real.log (2 / (c₀ / Real.exp K)) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨B * ((162 * N : ℕ) : ℝ) ^ 2 + ((162 * N : ℕ) : ℝ) ^ 2, fun L hL => ?_, ?_⟩
  swap
  · refine (torus_gap_le_one (by norm_num) _).trans ?_
    have h1 : (2 : ℝ) ≤ ((162 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 162 * N)
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h3 : 0 ≤ B * ((162 * N : ℕ) : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [add_div]
  by_cases hsmall : L < 162 * N
  · have h1 := torus_gap_le_one hL (uniform criticalCoupling)
    have h2 : 1 ≤ ((162 * N : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
      rw [one_le_div (by positivity)]
      exact pow_le_pow_left₀ hL0.le (by exact_mod_cast hsmall.le) 2
    have h3 : 0 ≤ B * ((162 * N : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
    linarith
  push Not at hsmall
  obtain ⟨n, hn⟩ : ∃ n, (L - 1) / 2 = n + 1 := ⟨(L - 1) / 2 - 1, by omega⟩
  set R := n + 1 with hR
  have hRL : 2 * R < L := by omega
  have hLR : L ≤ 3 * R := by omega
  set m := R / N with hm
  have hm27 : 27 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hNm : N * m ≤ R := Nat.mul_div_le R N
  have hRm : R < N * (m + 1) := by
    have := Nat.lt_div_mul_add (a := R) (b := N) (by omega)
    rw [← hm] at this
    linarith
  have h8 : 8 * m ≤ R := le_trans (Nat.mul_le_mul_right m hN8) hNm
  have hk : 1 ≤ m / 27 := by omega
  have hkL : L ≤ 162 * N * (m / 27) := by
    have h1 : m + 1 ≤ 54 * (m / 27) := by omega
    calc L ≤ 3 * (N * (m + 1)) := hLR.trans (Nat.mul_le_mul_left 3 hRm.le)
      _ ≤ 3 * (N * (54 * (m / 27))) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N h1)
      _ = 162 * N * (m / 27) := by ring
  have hR1 : 1 ≤ R := by omega
  have hnL : 2 * ((n : ℤ) + 1) < L := by omega
  have hdec : DecouplingUpTo criticalCoupling 1 1 m K := fun Λ J h η hJ P D hP hD ℓ h1 _ => hK Λ J h η hJ P D hP hD ℓ h1
  have hA0 : ∀ x ∈ torusBox m, x ∈ cube (R / 2) := fun x hx => torusBox_subset_cube (by omega) hx
  have hB1 : ∀ x ∈ torusBox m, x + far m ∈ cube (R / 2) := fun x hx => far_mem_cube (by omega) hx
  have hupper : ∀ w : Site, w = 0 ∨ w = far m → (∀ x ∈ torusBox m, x + w ∈ cube (R / 2)) →
      (expect (torusMeasure L (uniform criticalCoupling) fun _ => 0) fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤
        Real.exp K * cubeAverage m * (m : ℝ) ^ 6 := fun w hw hwc => by
    refine (torus_second_moment_le hL hβ hnL (by omega) (by omega) hw hdec).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (second_moment_le (by omega) w fun x hx y hy => (hfree R hR1 _ (hwc x hx) _ (hwc y hy)).1) (Real.exp_pos K).le
  have hAL : ∀ x ∈ torusBox m, x ∈ torusBox L := fun x hx => mem_torusBox.mpr fun i => by
    have := mem_torusBox.mp hx i
    constructor <;> omega
  have hBL : ∀ x ∈ torusBox m, x + far m ∈ torusBox L := fun x hx => far_mem_torusBox (by omega) hx
  have hbig : ∀ x ∈ cube (R / 2), x ∈ cube R := fun x hx => mem_cube.mpr fun i => by
    have := mem_cube.mp hx i
    constructor <;> omega
  have hlow : ∀ x ∈ torusBox m, ∀ y ∈ torusBox m, c₀ * cubeAverage m ≤
      expect (torusMeasure L (uniform criticalCoupling) fun _ => 0) fun σ => siteSpin x σ * siteSpin (y + far m) σ := fun x hx y hy => by
    have h1 := (hscale m R (by omega) hNm x hx y hy).trans (hfree R hR1 _ (hA0 x hx) _ (hB1 y hy)).2
    have h2 := free_pair_le_torus hL hβ (R := R) (by omega) (hbig x (hA0 x hx)) (hbig _ (hB1 y hy))
    simp only [siteSpin_torus hL (hAL x hx), siteSpin_torus hL (hBL y hy)]
    exact h1.trans h2
  have key := gap_of_pair (torusMeasure_pos (uniform criticalCoupling) fun _ => 0) (torusMeasure_sum _ _) (torus_flip hL _) (TorusAdj L)
    (fun _ _ => TorusAdj.symm) (torusAdj_irrefl (by omega)) (torus_localAt hL _ _) (fun x _ => torusAdj_card x) (torusColour L)
    (fun x hx y hy h => torusColour_ne (by omega) hx hy h) (fun x => foldHeight L x - (m - 1))
    (fun x hx y hy h => by rw [sub_sub_sub_cancel_right]; exact foldHeight_step hx hy h) (m := m) (by omega) (w := far m)
    (fun x hx => ⟨hAL x hx, ?_⟩) (fun x hx => ⟨hBL x hx, ?_⟩)
    (averages_pos hratio (by omega : 1 ≤ m)) hc₀ (Real.exp_pos K) hlow
    (by simpa using hupper 0 (.inl rfl) (by simpa using hA0)) (hupper (far m) (.inr rfl) hB1) hk (by omega)
  · have h1 := gap_rate hB0 hk hL hkL key
    have h2 : 0 ≤ ((162 * N : ℕ) : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
    linarith
  · have := mem_torusBox.mp hx 0
    simp only [foldHeight]
    rw [if_pos (by omega)]
    omega
  · have := mem_torusBox.mp hx 0
    simp only [foldHeight, Pi.add_apply, far_zero]
    rw [if_pos (by omega)]
    omega

end CriticalGlauber
