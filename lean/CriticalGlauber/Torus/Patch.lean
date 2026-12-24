-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Torus.Chart
public import CriticalGlauber.Mix.Region

/-!
# Patches of the periodic box, and the Ising law on the periodic box as a lattice law

A patch `P` of diameter `a` lies in a chart, a cube of radius `3 a`.  Given the spins in the outermost layer of the cube, the law of `P` does
not depend on the spins outside, and by the decoupling estimate on `ℤ³` it changes at most by the factor `exp (2 K)` with the spins in the layer.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

/-- The boundary condition matters only at the neighbours. -/
theorem isingMeasure_congr_boundary {S : Finset Site} (J : Couplings) (h : Site → ℝ) {η η' : Site → Bool}
    (hη : ∀ i, ∀ z ∈ edgeBases S i, (z ∉ S → η z = η' z) ∧ (z + unitVec i ∉ S → η (z + unitVec i) = η' (z + unitVec i))) :
    isingMeasure S J h η = isingMeasure S J h η' := by
  have hext : ∀ (σ : Config S) (z : Site), (z ∉ S → η z = η' z) → extend σ η z = extend σ η' z := fun σ z hz => by
    unfold extend
    split_ifs with h
    · rfl
    · exact hz h
  have hE : ∀ σ : Config S, isingEnergy S J h η σ = isingEnergy S J h η' σ := fun σ => by
    unfold isingEnergy
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun z hz => by rw [hext σ z (hη i z hz).1, hext σ _ (hη i z hz).2]
    · exact sum_congr rfl fun z hz => by rw [hext σ z fun hh => absurd hz hh]
  funext σ
  unfold isingMeasure isingWeight
  simp only [hE]

theorem marginalProb_congr_set {S S' : Finset Site} (h : S = S') (J : Couplings) (g : Site → ℝ) (η : Site → Bool) (P : Finset Site)
    (b : Site → Bool) : marginalProb (isingMeasure S J g η) P b = marginalProb (isingMeasure S' J g η) P b := by
  subst h
  rfl

/-- The conditional probability as a quotient. -/
theorem marginalProb_cond_eq {S : Finset Site} (ν : Config S → ℝ) {A P : Finset Site} (t : Config S) (b e : Site → Bool)
    (he : ∀ x : S, (x : Site) ∈ S \ A → t x = e x) :
    marginalProb (condMeasure ν A t) P b = jointProb ν P (S \ A) b e / marginalProb ν (S \ A) e := by
  have hf : fiber A t = univ.filter fun θ : Config S => ∀ x : S, (x : Site) ∈ S \ A → θ x = e x := ext fun θ => by
    rw [mem_fiber_iff_agree, mem_agree, mem_filter]
    exact ⟨fun h => ⟨mem_univ _, fun x hx => (h x hx).trans (he x hx)⟩, fun h x hx => (h.2 x hx).trans (he x hx).symm⟩
  unfold marginalProb jointProb condMeasure
  rw [hf, ← sum_filter, filter_filter, sum_div]
  refine sum_congr (ext fun θ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]

theorem jointProb_pos {S : Finset Site} {ν : Config S → ℝ} (hν : ∀ σ, 0 < ν σ) {P D : Finset Site} (hPD : Disjoint P D)
    (b e : Site → Bool) : 0 < jointProb ν P D b e := by
  classical
  refine sum_pos (fun σ _ => hν σ) ⟨fun x => if (x : Site) ∈ P then b x else e x, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · intro x hx
    simp [hx]
  · intro x hx
    simp [disjoint_right.mp hPD hx]

theorem marginalProb_pos {S : Finset Site} {ν : Config S → ℝ} (hν : ∀ σ, 0 < ν σ) (P : Finset Site) (b : Site → Bool) :
    0 < marginalProb ν P b :=
  sum_pos (fun σ _ => hν σ) ⟨fun x => b x, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩

theorem cyc_neg {L : ℕ} (hL : 1 ≤ L) (c : ℤ) : cyc L (-c) = cyc L c := by
  have h0 := Int.emod_nonneg c (by omega : (L : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos c (by omega : (0 : ℤ) < L)
  have h2 : (-c) % (L : ℤ) = if c % (L : ℤ) = 0 then 0 else L - c % L := by
    split_ifs with h
    · exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h))
    · have h3 : -c = (L - c % L) + L * (-(c / L) - 1) := by have := Int.emod_add_mul_ediv c L; linarith
      rw [h3, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [cyc, cyc, h2]
  split_ifs <;> omega

theorem abs_le_of_cyc_le {L : ℕ} (hL : 1 ≤ L) {c n k : ℤ} (hc : |c| ≤ k) (hk : k + n < L) (h : cyc L c ≤ n) : |c| ≤ n := by
  rw [abs_le] at hc
  have h0 := Int.emod_nonneg c (by omega : (L : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos c (by omega : (0 : ℤ) < L)
  rw [cyc] at h
  have hn : 0 ≤ n := by omega
  rw [emod_small hL (by omega) (by omega)] at h
  rw [abs_le]
  split_ifs at h <;> omega

variable {L : ℕ}

/-- The cost of a patch of the periodic box. -/
theorem torus_patch (hL : 1 ≤ L) {a : ℕ} (ha : 1 ≤ a) (haL : 50 * a ≤ L) {J : Couplings} {β K R : ℝ} (hJ : CouplingsBetween J β)
    (h : Site → ℝ) (hR : (a : ℝ) ≤ R) (hdec : DecouplingUpTo β 1 1 R K) : PatchDec (torusMeasure L J h) L a (2 * K) := by
  classical
  intro O P W hP hW hOP hdiam hfar
  have hμ := torusMeasure_pos (L := L) J h
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hK : 0 ≤ K := by
      have h1 := hdec ∅ J (fun _ => 0) (fun _ => true) hJ ∅ ∅ subset_rfl subset_rfl 1 le_rfl
        (le_trans (by exact_mod_cast ha) hR) (by simp) (by simp) (fun _ => true) (fun _ => true)
        (jointProb_pos (h4_isingMeasure_pos J _ _) (disjoint_empty_left _) _ _)
      exact (abs_nonneg _).trans h1
    exact (dec_empty O W).mono hμ (by positivity)
  set V := torusBox L \ O with hV
  have hPV : P ⊆ V := fun x hx => mem_sdiff.mpr ⟨hP hx, disjoint_right.mp hOP hx⟩
  -- the chart, its inner part and its outermost layer
  set S := (ball x₀ (3 * a)).filter fun z => wrap L z ∈ V with hS
  set I := (ball x₀ (3 * a - 1)).filter fun z => wrap L z ∈ V with hI
  have hSb : S ⊆ ball x₀ (3 * a) := filter_subset _ _
  have hIb : I ⊆ ball x₀ (3 * a - 1) := filter_subset _ _
  have hIS : I ⊆ S := fun z hz => mem_filter.mpr ⟨ball_mono (by omega) (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have hm : 2 * ((3 * (a : ℤ) - 1) + 1) < L := by omega
  set A := I.image (wrap L) with hA
  have hAV : A ⊆ V := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hz).2
  have hAcyc : ∀ y ∈ A, ∀ i, cyc L (y i - x₀ i) ≤ 3 * a - 1 := fun y hy i => by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    have h1 := mem_ball.mp (hIb hz) i
    have h2 : (wrap L z i - x₀ i) % (L : ℤ) = (z i - x₀ i) % L := by
      simp only [wrap, Int.emod_sub_emod]
    rw [cyc, h2]
    rw [abs_le] at h1
    rw [emod_small hL (by omega) (by omega)]
    split_ifs <;> omega
  -- every site of the patch lies in the inner part
  have hPA : P ⊆ A := fun x hx => by
    have hd := hdiam x hx x₀ hx₀
    have hbx := mem_torusBox.mp (hP hx)
    have hbx₀ := mem_torusBox.mp (hP hx₀)
    refine mem_image.mpr ⟨fun i => x₀ i + if (x i - x₀ i) % (L : ℤ) ≤ a then (x i - x₀ i) % L else (x i - x₀ i) % L - L, ?_, ?_⟩
    · have hw : wrap L (fun i => x₀ i + if (x i - x₀ i) % (L : ℤ) ≤ a then (x i - x₀ i) % L else (x i - x₀ i) % L - L) = x := by
        funext i
        have h1 := Int.emod_add_mul_ediv (x i - x₀ i) L
        have h2 := hbx i
        simp only [wrap]
        split_ifs
        · rw [show x₀ i + (x i - x₀ i) % (L : ℤ) = x i + L * (-((x i - x₀ i) / L)) by linarith, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt h2.1 h2.2
        · rw [show x₀ i + ((x i - x₀ i) % (L : ℤ) - L) = x i + L * (-((x i - x₀ i) / L) - 1) by linarith, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt h2.1 h2.2
      refine mem_filter.mpr ⟨mem_ball.mpr fun i => ?_, by rw [hw]; exact hPV hx⟩
      have h1 := hd i
      have h2 := Int.emod_nonneg (x i - x₀ i) (by omega : (L : ℤ) ≠ 0)
      have h3 := Int.emod_lt_of_pos (x i - x₀ i) (by omega : (0 : ℤ) < L)
      rw [cyc] at h1
      simp only [add_sub_cancel_left]
      rw [abs_le]
      split_ifs <;> omega
    · funext i
      have h1 := Int.emod_add_mul_ediv (x i - x₀ i) L
      have h2 := hbx i
      simp only [wrap]
      split_ifs
      · rw [show x₀ i + (x i - x₀ i) % (L : ℤ) = x i + L * (-((x i - x₀ i) / L)) by linarith, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt h2.1 h2.2
      · rw [show x₀ i + ((x i - x₀ i) % (L : ℤ) - L) = x i + L * (-((x i - x₀ i) / L) - 1) by linarith, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt h2.1 h2.2
  set P' := I.filter fun z => wrap L z ∈ P with hP'
  have hP'I : P' ⊆ I := filter_subset _ _
  set J' : Couplings := fun x => J (wrap L x) with hJ'
  set h' : Site → ℝ := fun x => h (wrap L x) with hh'
  have hJ'b : CouplingsBetween J' β := fun x i => hJ (wrap L x) i
  refine dec_of_average hμ (I := A) (disjoint_right.mpr fun x hx => (mem_sdiff.mp (hAV hx)).2) ?_ fun σ τ τ' hτ hτ' => ?_
  · refine disjoint_left.mpr fun y hy hyA => ?_
    obtain ⟨i, hi⟩ := hfar x₀ hx₀ y hy
    have h1 := hAcyc y hyA i
    rw [← cyc_neg hL, neg_sub] at h1
    omega
  -- the Ising law in the chart, with the boundary condition of `σ`
  set ν := isingMeasure S J' h' (periodic L σ) with hν
  have hνpos : ∀ θ, 0 < ν θ := h4_isingMeasure_pos J' h' _
  have key : ∀ τ : Config (torusBox L), τ ∈ agree O σ →
      Real.exp (-K) * marginalProb ν P' (periodic L σ) ≤ condMass (torusMeasure L J h) A τ P σ ∧
        condMass (torusMeasure L J h) A τ P σ ≤ Real.exp K * marginalProb ν P' (periodic L σ) := by
    intro τ hτ
    set t : Config S := fun z => periodic L τ z with ht
    have hSI : S ∩ I = I := inter_eq_right.mpr hIS
    have hbound : isingMeasure (S ∩ I) J' h' (periodic L τ) = isingMeasure (S ∩ I) J' h' (extend t (periodic L σ)) := by
      refine isingMeasure_congr_boundary J' h' fun i z hz => ?_
      have hsub : S ∩ I ⊆ ball x₀ (3 * a - 1) := inter_subset_right.trans hIb
      have hval : ∀ z ∈ ball x₀ (3 * a), periodic L τ z = extend t (periodic L σ) z := fun z hz => by
        unfold extend
        split_ifs with hzS
        · rfl
        · have h1 : wrap L z ∉ V := fun hh => hzS (mem_filter.mpr ⟨hz, hh⟩)
          have h2 : wrap L z ∈ O := by
            by_contra h3
            exact h1 (mem_sdiff.mpr ⟨wrap_mem hL z, h3⟩)
          rw [periodic_eq hL, periodic_eq hL]
          exact mem_agree.mp hτ ⟨wrap L z, wrap_mem hL z⟩ h2
      have h1 := edgeBases_subset_ball hsub i hz
      have h2 := step_mem_ball hsub hz
      rw [sub_add_cancel] at h1 h2
      exact ⟨fun _ => hval z h1, fun _ => hval _ h2⟩
    have hmass : condMass (torusMeasure L J h) A τ P σ =
        jointProb ν P' (S \ I) (periodic L σ) (periodic L τ) / marginalProb ν (S \ I) (periodic L τ) := by
      rw [condMass_chart hL hIb hm J h τ σ hPA, marginalProb_congr_set hSI.symm, hbound,
        ← h4_marginalProb_cond I J' h' (periodic L σ) t P' hP'I]
      exact marginalProb_cond_eq ν t _ _ fun x _ => rfl
    have hdisj : Disjoint P' (S \ I) := disjoint_sdiff.mono_left hP'I
    have hj := jointProb_pos hνpos hdisj (periodic L σ) (periodic L τ)
    have hl := hdec S J' h' (periodic L σ) hJ'b P' (S \ I) (hP'I.trans hIS) sdiff_subset a (by exact_mod_cast ha) hR
      (fun x hx y hy => ?_) (fun x hx y hy => ?_) (periodic L σ) (periodic L τ) hj
    · have p₁ := marginalProb_pos hνpos P' (periodic L σ)
      have p₂ := marginalProb_pos hνpos (S \ I) (periodic L τ)
      have hpos := div_pos hj (mul_pos p₁ p₂)
      rw [← hν, abs_le, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos] at hl
      rw [hmass]
      constructor
      · rw [le_div_iff₀ p₂]
        have := (le_div_iff₀ (mul_pos p₁ p₂)).mp hl.1
        linarith
      · rw [div_le_iff₀ p₂]
        have := (div_le_iff₀ (mul_pos p₁ p₂)).mp hl.2
        linarith
    · rw [one_mul]
      have hd : supDist x y ≤ a := supDist_le_iff.mpr fun i => by
        have h1 := mem_ball.mp (hIb (hP'I hx)) i
        have h2 := mem_ball.mp (hIb (hP'I hy)) i
        have h3 := hdiam _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 i
        rw [cyc, wrap_sub_emod, ← cyc] at h3
        refine abs_le_of_cyc_le hL (k := 6 * a) ?_ (by omega) h3
        rw [abs_le] at h1 h2 ⊢
        omega
      exact_mod_cast hd
    · rw [one_mul]
      obtain ⟨hyS, hyI⟩ := mem_sdiff.mp hy
      have h1 : y ∉ ball x₀ (3 * a - 1) := fun hh => hyI (mem_filter.mpr ⟨hh, (mem_filter.mp hyS).2⟩)
      rw [mem_ball] at h1
      push_neg at h1
      obtain ⟨i, hi⟩ := h1
      have h2 := mem_ball.mp (hIb (hP'I hx)) i
      have h3 := hdiam _ (mem_filter.mp hx).2 _ hx₀ i
      have h4 : (wrap L x i - x₀ i) % (L : ℤ) = (x i - x₀ i) % L := by simp only [wrap, Int.emod_sub_emod]
      rw [cyc, h4, ← cyc] at h3
      have h5 := abs_le_of_cyc_le hL (k := 3 * a) (by omega) (by omega) h3
      have h6 : a - 1 < supDist x y := lt_supDist_iff.mpr ⟨i, by
        rw [abs_le] at h5
        rcases lt_abs.mp hi with hi | hi
        · exact lt_abs.mpr (.inr (by omega))
        · exact lt_abs.mpr (.inl (by omega))⟩
      exact_mod_cast (by omega : a ≤ supDist x y)
  have h1 := (key τ hτ).2
  have h2 := (key τ' hτ').1
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos K)] at h2
  calc _ ≤ Real.exp K * marginalProb ν P' (periodic L σ) := h1
    _ ≤ Real.exp K * (Real.exp K * condMass (torusMeasure L J h) A τ' P σ) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos K).le
    _ = _ := by rw [two_mul, Real.exp_add, mul_assoc]

/-- The Ising law on the periodic box, with a decoupling estimate on `ℤ³` up to the scale `M`. -/
theorem torus_latticeLaw {M : ℕ} (hL : 1 ≤ L) (hM : 50 ≤ M) {J : Couplings} {β : ℝ} (hJ : CouplingsBetween J β) (h : Site → ℝ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : (M : ℝ) ≤ R) (hdec : DecouplingUpTo β 1 1 R K) :
    LatticeLaw (torusMeasure L J h) L M (24 * β) (2 * K) where
  period := hL
  scale := hM
  cost₁ := by have := (hJ 0 0).1.trans (hJ 0 0).2; positivity
  cost₂ := by positivity
  pos := torusMeasure_pos J h
  sum := torusMeasure_sum J h
  inj _ hx _ hy hxy := torusBox_inj hx hy hxy
  markov := torus_markov hL J h
  site := torus_site hL hJ h
  patch a ha haL haM := torus_patch hL ha haL hJ h (le_trans (by exact_mod_cast haM) hR) hdec

end

end CriticalGlauber
