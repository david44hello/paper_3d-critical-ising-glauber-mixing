-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Conditional
public import CriticalGlauber.Mix.Cut
public import CriticalGlauber.Proofs.Entropy

/-!
# The recursion over the scales

`LatticeLaw μ L M K₁ K₂` collects what is needed of a law: positivity, the Markov property for neighbours modulo `L`, the decoupling of
single sites at the cost `K₁` and of patches up to the scale `M` at the cost `K₂`.  The factorization of the entropy and of the variance
into single sites then holds with the constant `(∏ s_i)^P exp (8 C₀ ∑ s_i² / M²)`, where `s` are the sides of a container of `Λ`, and
`C₀ = cutCost K₁ K₂` and `P` depend only on `K₁` and `K₂`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

/-- The properties of a law that the recursion uses. -/
structure LatticeLaw {Λ : Finset Site} (μ : Config Λ → ℝ) (L M : ℕ) (K₁ K₂ : ℝ) : Prop where
  period : 1 ≤ L
  scale : 50 ≤ M
  cost₁ : 0 ≤ K₁
  cost₂ : 0 ≤ K₂
  pos : ∀ σ, 0 < μ σ
  sum : ∑ σ, μ σ = 1
  inj : ∀ x ∈ Λ, ∀ y ∈ Λ, (∀ i, (x i - y i) % (L : ℤ) = 0) → x = y
  markov : MarkovDec μ L
  site : SiteDec μ K₁
  patch : ∀ a : ℕ, 1 ≤ a → 50 * a ≤ L → a ≤ M → PatchDec μ L a K₂

variable {Λ : Finset Site} {μ : Config Λ → ℝ} {L M : ℕ} {K₁ K₂ : ℝ} {V : Finset Site} {p : Site} {s : Fin 3 → ℕ}

theorem Container.shorten {i : Fin 3} {V' : Finset Site} {p' : Site} {r : ℕ} (hc : Container L V p s) (hV : V' ⊆ V) (hr : 1 ≤ r)
    (hr' : 7 * r ≤ 6 * s i) (hsL : s i ≤ L) (hp : ∀ j, j ≠ i → ∀ x, res L p' x j = res L p x j) (h : ∀ x ∈ V', res L p' x i < r) :
    Container L V' p' (Function.update s i r) where
  mem x hx j := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact h x hx
    · rw [Function.update_of_ne hj, hp j hj]
      exact hc.mem x (hV hx) j
  pos j := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hj]
      exact hc.pos j
  size j := by
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne hj]
      exact hc.size j

/-- One cut. -/
theorem LatticeLaw.exists_cut (h : LatticeLaw μ L M K₁ K₂) (hV : V ⊆ Λ) (hc : Container L V p s) {i : Fin 3} (hi : ∀ j, s j ≤ s i)
    (h2 : 2 ≤ s i) : ∃ (U W : Finset Site) (p₁ p₂ : Site) (r : ℕ), U ⊆ V ∧ W ⊆ V ∧ Disjoint U W ∧ 1 ≤ r ∧ 7 * r ≤ 6 * s i ∧
      Container L (V \ W) p₁ (Function.update s i r) ∧ Container L (V \ U) p₂ (Function.update s i r) ∧
      Dec μ (Λ \ V) U W (cutCost K₁ K₂ * (1 + ((s i : ℝ) / M) ^ 2)) := by
  classical
  have hL := h.period
  have hsL : s i ≤ L := by have := hc.size i; omega
  obtain ⟨hm1, hm2, hm3, hm4⟩ := quarter_facts h2
  set m := max 1 (s i / 4) with hm
  set U := V.filter fun x => res L p x i < m with hU
  -- the rest without the first layers
  have hcU : Container L (V \ U) (Function.update p i (p i + m)) (Function.update s i (s i - m)) := by
    refine hc.shorten sdiff_subset (by omega) (by omega) hsL (fun j hj x => res_shift_ne p x hj _) fun x hx => ?_
    obtain ⟨hxV, hxU⟩ := mem_sdiff.mp hx
    have h1 : ¬ res L p x i < m := fun hh => hxU (mem_filter.mpr ⟨hxV, hh⟩)
    have h2 := hc.mem x hxV i
    rw [res_shift hL p x i (by omega) (by omega), ite_eq_left (by omega)]
    omega
  -- the last layers
  obtain ⟨W, p₁, hWV, hUW, hcW, hsep⟩ : ∃ (W : Finset Site) (p₁ : Site), W ⊆ V ∧ Disjoint U W ∧
      Container L (V \ W) p₁ (Function.update s i (s i - m)) ∧
      ∀ x ∈ V, res L p x i < m → ∀ y ∈ W, (s i : ℤ) < 8 * cyc L (x i - y i) := by
    rcases hc.size i with hfull | harc
    · refine ⟨V.filter fun x => (L : ℤ) / 2 ≤ res L p x i ∧ res L p x i < (L : ℤ) / 2 + m,
        Function.update p i (p i + ((L : ℤ) / 2 + m)), filter_subset _ _, ?_, ?_, ?_⟩
      · refine disjoint_left.mpr fun x hx hy => ?_
        have h1 := (mem_filter.mp hx).2
        have h2 := (mem_filter.mp hy).2
        omega
      · refine hc.shorten sdiff_subset (by omega) (by omega) hsL (fun j hj x => res_shift_ne p x hj _) fun x hx => ?_
        obtain ⟨hxV, hxW⟩ := mem_sdiff.mp hx
        have h1 : ¬ ((L : ℤ) / 2 ≤ res L p x i ∧ res L p x i < (L : ℤ) / 2 + m) := fun hh => hxW (mem_filter.mpr ⟨hxV, hh⟩)
        have h2 := res_lt hL p x i
        rw [res_shift hL p x i (by omega) (by omega)]
        split_ifs <;> omega
      · intro x hx hxm y hy
        have h1 := (mem_filter.mp hy).2
        have h2 := res_nonneg hL p x i
        rw [cyc, sub_emod_res hL p]
        split_ifs <;> omega
    · refine ⟨V.filter fun x => ((s i - m : ℕ) : ℤ) ≤ res L p x i, p, filter_subset _ _, ?_, ?_, ?_⟩
      · refine disjoint_left.mpr fun x hx hy => ?_
        have h1 := (mem_filter.mp hx).2
        have h2 := (mem_filter.mp hy).2
        omega
      · refine hc.shorten sdiff_subset (by omega) (by omega) hsL (fun _ _ _ => rfl) fun x hx => ?_
        obtain ⟨hxV, hxW⟩ := mem_sdiff.mp hx
        exact not_le.mp fun hh => hxW (mem_filter.mpr ⟨hxV, hh⟩)
      · intro x hx hxm y hy
        obtain ⟨hyV, h1⟩ := mem_filter.mp hy
        have h2 := res_nonneg hL p x i
        have h3 := hc.mem y hyV i
        rw [cyc, sub_emod_res hL p]
        split_ifs <;> omega
  refine ⟨U, W, p₁, _, s i - m, filter_subset _ _, hWV, hUW, by omega, by omega, hcW, hcU, ?_⟩
  have hK₁ := h.cost₁
  have hK₂ := h.cost₂
  have hq : 0 ≤ ((s i : ℝ) / M) ^ 2 := by positivity
  by_cases hsmall : s i < 50
  · have hcard : U.card ≤ 125000 := by
      refine (card_le_card (filter_subset _ _)).trans ((card_le_of_container hL h.inj hV hc (n := 50) fun j => ?_).trans (by norm_num))
      have := hi j
      omega
    refine (dec_of_sites h.pos hK₁ h.site ((filter_subset _ _).trans hV) (sdiff_disjoint.mono_right (filter_subset _ _)) hUW
      hcard).mono h.pos ?_
    rw [cutCost]
    push_cast
    nlinarith [mul_nonneg hK₁ hq, mul_nonneg hK₂ hq]
  · push_neg at hsmall
    have ha : min (s i) M / 50 = min (s i) M / 50 := rfl
    have hM := h.scale
    refine (dec_of_layers h.pos hL hV hc hi h.markov hm1 (by omega) (a := min (s i) M / 50) (by omega) hK₂
      (h.patch _ (by omega) (by omega) (by omega)) hWV hUW fun x hx hxm y hy => ?_).mono h.pos ?_
    · have := hsep x hx hxm y hy
      omega
    · have hcount := patch_count hM hsmall ha
      rw [cutCost]
      nlinarith [mul_le_mul_of_nonneg_right hcount hK₂, mul_nonneg hK₁ hq]

theorem cutCost_nonneg (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) : 0 ≤ cutCost K₁ K₂ := by
  unfold cutCost
  positivity

/-- The constant of the recursion. -/
def scaleConst (C₀ : ℝ) (P M : ℕ) (s : Fin 3 → ℕ) : ℝ :=
  (∏ i, (s i : ℝ)) ^ P * Real.exp (8 * C₀ * (∑ i, (s i : ℝ) ^ 2) / (M : ℝ) ^ 2)

theorem scaleConst_step {C₀ : ℝ} (hC : 0 ≤ C₀) {P : ℕ} (hP : 2 * Real.exp (2 * C₀) * (6 / 7) ^ P ≤ 1) {i : Fin 3} {r : ℕ}
    (hr : 7 * r ≤ 6 * s i) : 2 * Real.exp (2 * (C₀ * (1 + ((s i : ℝ) / M) ^ 2))) * scaleConst C₀ P M (Function.update s i r) ≤
      scaleConst C₀ P M s := by
  have hr' : (r : ℝ) ≤ 6 / 7 * s i := by
    have : (7 * r : ℝ) ≤ 6 * s i := by exact_mod_cast hr
    linarith
  have hs0 : (0 : ℝ) ≤ s i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hprod : ∏ j, ((Function.update s i r j : ℕ) : ℝ) ≤ 6 / 7 * ∏ j, (s j : ℝ) := by
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => (s j : ℝ)) (mem_univ i), Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr' (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hsum : ∑ j, ((Function.update s i r j : ℕ) : ℝ) ^ 2 ≤ ∑ j, (s j : ℝ) ^ 2 - (s i : ℝ) ^ 2 / 4 := by
    rw [← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun j => (s j : ℝ) ^ 2) (mem_univ i), Function.update_self,
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    nlinarith
  have hpow := pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) hprod P
  have hexp : 2 * (C₀ * (1 + ((s i : ℝ) / M) ^ 2)) + 8 * C₀ * (∑ j, ((Function.update s i r j : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2 ≤
      2 * C₀ + 8 * C₀ * (∑ j, (s j : ℝ) ^ 2) / (M : ℝ) ^ 2 := by
    have h1 : 8 * C₀ * (∑ j, ((Function.update s i r j : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2 ≤
        8 * C₀ * (∑ j, (s j : ℝ) ^ 2 - (s i : ℝ) ^ 2 / 4) / (M : ℝ) ^ 2 := by gcongr
    have h2 : 8 * C₀ * (∑ j, (s j : ℝ) ^ 2 - (s i : ℝ) ^ 2 / 4) / (M : ℝ) ^ 2 =
        8 * C₀ * (∑ j, (s j : ℝ) ^ 2) / (M : ℝ) ^ 2 - 2 * (C₀ * ((s i : ℝ) / M) ^ 2) := by ring
    linarith
  unfold scaleConst
  have hp0 : 0 ≤ (∏ j, (s j : ℝ)) ^ P := pow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) P
  calc 2 * Real.exp (2 * (C₀ * (1 + ((s i : ℝ) / M) ^ 2))) * ((∏ j, ((Function.update s i r j : ℕ) : ℝ)) ^ P *
        Real.exp (8 * C₀ * (∑ j, ((Function.update s i r j : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2))
      = 2 * (∏ j, ((Function.update s i r j : ℕ) : ℝ)) ^ P * Real.exp (2 * (C₀ * (1 + ((s i : ℝ) / M) ^ 2)) +
        8 * C₀ * (∑ j, ((Function.update s i r j : ℕ) : ℝ) ^ 2) / (M : ℝ) ^ 2) := by rw [Real.exp_add]; ring
    _ ≤ 2 * (6 / 7 * ∏ j, (s j : ℝ)) ^ P * Real.exp (2 * C₀ + 8 * C₀ * (∑ j, (s j : ℝ) ^ 2) / (M : ℝ) ^ 2) := by gcongr
    _ = 2 * Real.exp (2 * C₀) * (6 / 7) ^ P * ((∏ j, (s j : ℝ)) ^ P * Real.exp (8 * C₀ * (∑ j, (s j : ℝ) ^ 2) / (M : ℝ) ^ 2)) := by
        rw [Real.exp_add, mul_pow]; ring
    _ ≤ 1 * ((∏ j, (s j : ℝ)) ^ P * Real.exp (8 * C₀ * (∑ j, (s j : ℝ) ^ 2) / (M : ℝ) ^ 2)) := by gcongr
    _ = _ := one_mul _

/-- The recursion for a functional `H` of the free set. -/
theorem LatticeLaw.recursion (h : LatticeLaw μ L M K₁ K₂) (H : Finset Site → ℝ) (e : Site → ℝ) (he : ∀ x, 0 ≤ e x)
    (hsmall : ∀ V ⊆ Λ, V.card ≤ 1 → H V ≤ ∑ x ∈ V, e x)
    (hcut : ∀ (V U W : Finset Site) (K : ℝ), V ⊆ Λ → U ⊆ V → W ⊆ V → Disjoint U W → 0 ≤ K → Dec μ (Λ \ V) U W K →
      H V ≤ Real.exp (2 * K) * (H (V \ W) + H (V \ U)))
    {P : ℕ} (hP : 2 * Real.exp (2 * cutCost K₁ K₂) * (6 / 7) ^ P ≤ 1) (n : ℕ) :
    ∀ (V : Finset Site) (p : Site) (s : Fin 3 → ℕ), V ⊆ Λ → Container L V p s → ∑ i, s i ≤ n →
      H V ≤ scaleConst (cutCost K₁ K₂) P M s * ∑ x ∈ V, e x := by
  have hC := cutCost_nonneg h.cost₁ h.cost₂
  induction n with
  | zero =>
    intro V p s hV hc hn
    have h1 := hc.pos 0
    have h2 := single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (mem_univ (0 : Fin 3))
    omega
  | succ n ih =>
    intro V p s hV hc hn
    obtain ⟨i, hi⟩ := Finite.exists_max s
    have hE : 0 ≤ ∑ x ∈ V, e x := sum_nonneg fun x _ => he x
    by_cases h2 : 2 ≤ s i
    · obtain ⟨U, W, p₁, p₂, r, hUV, hWV, hUW, hr1, hr, hcW, hcU, hdec⟩ := h.exists_cut hV hc hi h2
      have hsum : ∑ j, Function.update s i r j ≤ n := by
        have h3 := add_sum_erase univ s (mem_univ i)
        have h4 := add_sum_erase univ (Function.update s i r) (mem_univ i)
        rw [Function.update_self, sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_erase hj) r s] at h4
        change r + ∑ j ∈ univ.erase i, s j = _ at h4
        omega
      have hG : 0 ≤ scaleConst (cutCost K₁ K₂) P M (Function.update s i r) :=
        mul_nonneg (pow_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _) P) (Real.exp_pos _).le
      have i₁ := ih _ p₁ _ (sdiff_subset.trans hV) hcW hsum
      have i₂ := ih _ p₂ _ (sdiff_subset.trans hV) hcU hsum
      have s₁ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := V) (t := W)) fun x _ _ => he x) hG
      have s₂ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := V) (t := U)) fun x _ _ => he x) hG
      have hK : 0 ≤ cutCost K₁ K₂ * (1 + ((s i : ℝ) / M) ^ 2) := by positivity
      refine (hcut V U W _ hV hUV hWV hUW hK hdec).trans ?_
      calc _ ≤ Real.exp (2 * (cutCost K₁ K₂ * (1 + ((s i : ℝ) / M) ^ 2))) *
            (scaleConst (cutCost K₁ K₂) P M (Function.update s i r) * ∑ x ∈ V, e x +
              scaleConst (cutCost K₁ K₂) P M (Function.update s i r) * ∑ x ∈ V, e x) :=
            mul_le_mul_of_nonneg_left (add_le_add (i₁.trans s₁) (i₂.trans s₂)) (Real.exp_pos _).le
        _ = 2 * Real.exp (2 * (cutCost K₁ K₂ * (1 + ((s i : ℝ) / M) ^ 2))) *
            scaleConst (cutCost K₁ K₂) P M (Function.update s i r) * ∑ x ∈ V, e x := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (scaleConst_step hC hP hr) hE
    · have hs : ∀ j, s j = 1 := fun j => by
        have h3 := hc.pos j
        have h4 := hi j
        omega
      have hcard : V.card ≤ 1 := by simpa using card_le_of_container h.period h.inj hV hc (n := 1) fun j => (hs j).le
      refine (hsmall V hV hcard).trans (le_mul_of_one_le_left hE ?_)
      unfold scaleConst
      simp only [hs, Nat.cast_one, prod_const_one, one_pow, one_mul]
      exact Real.one_le_exp (by positivity)

theorem exists_recursion_power (C₀ : ℝ) : ∃ P : ℕ, 2 * Real.exp (2 * C₀) * (6 / 7) ^ P ≤ 1 := by
  have h0 : 0 < 2 * Real.exp (2 * C₀) := by positivity
  obtain ⟨P, hP⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr h0) (by norm_num : (6 / 7 : ℝ) < 1)
  exact ⟨P, by
    have := mul_le_mul_of_nonneg_left hP.le h0.le
    rwa [mul_inv_cancel₀ h0.ne'] at this⟩

/-! ### Entropy and variance -/

theorem condMeasure_all (h1 : ∑ σ, μ σ = 1) (σ : Config Λ) : condMeasure μ Λ σ = μ := by
  have hf : fiber Λ σ = univ := ext fun τ => by
    rw [h4_mem_fiber_iff]
    exact iff_of_true (fun x hx => absurd x.property hx) (mem_univ τ)
  funext τ
  rw [condMeasure, hf, ite_eq_left (mem_univ τ), h1, div_one]

theorem expect_constant (h1 : ∑ σ, μ σ = 1) (c : ℝ) : expect μ (fun _ => c) = c := by
  rw [expect, ← sum_mul, h1, one_mul]

/-- The factorization of the entropy and the Poincaré inequality of a lattice law in a container. -/
theorem LatticeLaw.factorization (h : LatticeLaw μ L M K₁ K₂) (hc : Container L Λ p s) {P : ℕ}
    (hP : 2 * Real.exp (2 * cutCost K₁ K₂) * (6 / 7) ^ P ≤ 1) :
    (∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) → entropy μ f ≤ scaleConst (cutCost K₁ K₂) P M s * singleEnt μ f) ∧
      ∀ f : Config Λ → ℝ, variance μ f ≤ scaleConst (cutCost K₁ K₂) P M s * dirichletForm μ f := by
  constructor
  · intro f hf
    have hr := h.recursion (fun V => expect μ (localEnt μ V f)) (fun x => expect μ (localEnt μ {x} f))
      (fun x => site_entropy_nonneg h.pos x hf) (fun V hV hcard => ?_)
      (fun V U W K hV hU hW hUW _ hd => entropy_two_block h.pos hV hU hW hUW hd hf) hP _ Λ p s subset_rfl hc le_rfl
    · have he : expect μ (localEnt μ Λ f) = entropy μ f := by
        have hh : localEnt μ Λ f = fun _ => entropy μ f := funext fun σ => by rw [localEnt, condMeasure_all h.sum]
        rw [hh, expect_constant h.sum]
      rw [he] at hr
      exact hr
    · rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [sum_empty, show localEnt μ ∅ f = fun _ => 0 from funext fun σ => localEnt_empty h.pos f σ, expect_constant h.sum]
      · rw [eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one_iff.mp hcard hy hx⟩, sum_singleton]
  · intro f
    have hr := h.recursion (fun V => expect μ (condVar μ V f)) (fun x => expect μ (condVar μ {x} f))
      (fun x => h6_expect_nonneg μ (fun σ => (h.pos σ).le) _ fun σ => condVar_nonneg h.pos _ f σ) (fun V hV hcard => ?_)
      (fun V U W K hV hU hW hUW hK hd => variance_two_block h.pos hV hU hW hUW hK hd f) hP _ Λ p s subset_rfl hc le_rfl
    · have he : expect μ (condVar μ Λ f) = variance μ f := by
        have hh : condVar μ Λ f = fun _ => variance μ f := funext fun σ => by rw [condVar, condMeasure_all h.sum]
        rw [hh, expect_constant h.sum]
      rw [he] at hr
      exact hr
    · rcases V.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [sum_empty, show condVar μ ∅ f = fun _ => 0 from funext fun σ => condVar_empty h.pos f σ, expect_constant h.sum]
      · rw [eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => card_le_one_iff.mp hcard hy hx⟩, sum_singleton]

end

end CriticalGlauber
