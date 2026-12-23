-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Recursion
public import CriticalGlauber.Mix.Energy
public import CriticalGlauber.Proofs.SmallVolume

/-!
# The Ising law on a region is a lattice law

A region in a box of side `L` is compared modulo `2 L`, so that no two of its sites are neighbours around the back.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

theorem mass_restrict (μ : Config Λ → ℝ) {S T : Finset Site} (h : ∀ x ∈ Λ, x ∈ S ↔ x ∈ T) (σ : Config Λ) :
    mass μ S σ = mass μ T σ := by
  refine sum_congr (ext fun τ => ?_) fun _ _ => rfl
  rw [mem_agree, mem_agree]
  exact forall_congr' fun x => by rw [h x x.property]

/-- Decoupling from an estimate for the logarithm of the conditional laws. -/
theorem dec_of_condLaw (hμ : ∀ σ, 0 < μ σ) {O P W : Finset Site} (hP : P ⊆ Λ) (hW : W ⊆ Λ) (hOP : Disjoint O P) {K : ℝ}
    (h : ∀ (σ : Config Λ) (b e : Site → Bool), 0 < jointProb (condLaw μ (Λ \ O) σ) P (W \ O) b e →
      |Real.log (jointProb (condLaw μ (Λ \ O) σ) P (W \ O) b e /
        (marginalProb (condLaw μ (Λ \ O) σ) P b * marginalProb (condLaw μ (Λ \ O) σ) (W \ O) e))| ≤ K) : Dec μ O P W K := fun σ => by
  set c : Site → Bool := extend σ fun _ => false with hc
  have hcσ : ∀ x : Λ, σ x = c x := fun x => by simp [hc, extend, x.property]
  have hPV : P ⊆ Λ \ O := fun x hx => mem_sdiff.mpr ⟨hP hx, disjoint_right.mp hOP hx⟩
  have hWV : W \ O ⊆ Λ \ O := sdiff_subset_sdiff hW subset_rfl
  have hσ := self_mem_agree (Λ \ (Λ \ O)) σ
  have e₀ : mass μ (Λ \ (Λ \ O)) σ = mass μ O σ := mass_restrict μ (fun x hx => by simp [hx]) σ
  have e₁ : mass μ (Λ \ (Λ \ O) ∪ P) σ = mass μ (O ∪ P) σ := mass_restrict μ (fun x hx => by simp [hx]) σ
  have e₂ : mass μ (Λ \ (Λ \ O) ∪ W \ O) σ = mass μ (O ∪ W) σ := mass_restrict μ (fun x hx => by simp [hx]; tauto) σ
  have e₃ : mass μ (Λ \ (Λ \ O) ∪ (P ∪ W \ O)) σ = mass μ (O ∪ P ∪ W) σ := mass_restrict μ (fun x hx => by simp [hx]; tauto) σ
  have hj : jointProb (condLaw μ (Λ \ O) σ) P (W \ O) c c = mass μ (O ∪ P ∪ W) σ / mass μ O σ := by
    rw [jointProb_eq_marginal _ P (W \ O) c c c (fun _ _ _ => rfl) fun _ _ _ => rfl,
      marginalProb_cond μ (union_subset hPV hWV) hσ fun x _ => hcσ x, e₀, e₃]
  have p₀ := mass_pos hμ O σ
  have p₁ := mass_pos hμ (O ∪ P) σ
  have p₂ := mass_pos hμ (O ∪ W) σ
  have p₃ := mass_pos hμ (O ∪ P ∪ W) σ
  have hl := h σ c c (by rw [hj]; positivity)
  rw [hj, marginalProb_cond μ hPV hσ fun x _ => hcσ x, marginalProb_cond μ hWV hσ fun x _ => hcσ x, e₀, e₁, e₂] at hl
  generalize mass μ O σ = m₀ at *
  generalize mass μ (O ∪ P) σ = m₁ at *
  generalize mass μ (O ∪ W) σ = m₂ at *
  generalize mass μ (O ∪ P ∪ W) σ = m₃ at *
  have hq : m₃ / m₀ / (m₁ / m₀ * (m₂ / m₀)) = m₃ * m₀ / (m₁ * m₂) := by field_simp
  have hpos : 0 < m₃ * m₀ / (m₁ * m₂) := by positivity
  rw [hq, abs_le, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos] at hl
  exact ⟨(le_div_iff₀ (by positivity)).mp hl.1, (div_le_iff₀ (by positivity)).mp hl.2⟩

/-- The terms of the energy in a region. -/
def regionTerm (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (b : Σ _ : Option (Fin 3), Site) (σ : Config Λ) : ℝ :=
  match b with
  | ⟨none, x⟩ => h x * spin (extend σ η x)
  | ⟨some i, x⟩ => J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))

def regionEnds (Λ : Finset Site) (b : Σ _ : Option (Fin 3), Site) : Finset Site :=
  match b with
  | ⟨none, x⟩ => {x} ∩ Λ
  | ⟨some i, x⟩ => {x, x + unitVec i} ∩ Λ

def regionTerms (Λ : Finset Site) : Finset (Σ _ : Option (Fin 3), Site) :=
  univ.sigma fun o => match o with
    | none => Λ
    | some i => edgeBases Λ i

theorem isingEnergy_eq (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    isingEnergy Λ J h η σ = ∑ b ∈ regionTerms Λ, regionTerm Λ J h η b σ := by
  rw [regionTerms, sum_sigma, Fintype.sum_option, add_comm]
  rfl

theorem extend_congr {σ τ : Config Λ} (η : Site → Bool) {y : Site} (h : ∀ x : Λ, (x : Site) = y → σ x = τ x) :
    extend σ η y = extend τ η y := by
  unfold extend
  split_ifs with hy
  · exact h ⟨y, hy⟩ rfl
  · rfl

theorem regionTerm_dependsOn (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (b : Σ _ : Option (Fin 3), Site) :
    DependsOn (regionEnds Λ b) (regionTerm Λ J h η b) := fun σ τ hστ => by
  obtain ⟨o, x⟩ := b
  cases o with
  | none =>
    simp only [regionTerm]
    rw [extend_congr η fun y hy => hστ y (mem_inter.mpr ⟨mem_singleton.mpr hy, y.property⟩)]
  | some i =>
    simp only [regionTerm]
    rw [extend_congr η (y := x) fun y hy => hστ y (mem_inter.mpr ⟨mem_insert.mpr (.inl hy), y.property⟩),
      extend_congr η (y := x + unitVec i) fun y hy =>
        hστ y (mem_inter.mpr ⟨mem_insert.mpr (.inr (mem_singleton.mpr hy)), y.property⟩)]

theorem torusAdj_step (L : ℕ) (x : Site) (i : Fin 3) : TorusAdj L x (x + unitVec i) :=
  ⟨i, fun j hj => by simp [unitVec, hj], .inl (by simp [unitVec])⟩

theorem torusAdj_step' (L : ℕ) (x : Site) (i : Fin 3) : TorusAdj L (x + unitVec i) x :=
  ⟨i, fun j hj => by simp [unitVec, hj], .inr (by simp [unitVec])⟩

theorem region_markov (L : ℕ) (J : Couplings) (h : Site → ℝ) (η : Site → Bool) : MarkovDec (isingMeasure Λ J h η) L := by
  classical
  intro O U W hU hOU hUW hnb
  refine dec_of_energy (h4_partition_pos Λ J h η) (fun _ => rfl) hOU hUW fun τ τ' hτ ρ ρ' => ?_
  simp only [isingEnergy_eq]
  refine (second_difference_le (empty_subset _) (regionTerm Λ J h η) (regionEnds Λ) (fun b _ => regionTerm_dependsOn J h η b)
    (β := 0) (fun b hb => absurd hb (notMem_empty b)) (O := O) (fun b _ _ => ?_) hτ ρ ρ').trans (by simp)
  obtain ⟨o, x⟩ := b
  by_cases hd : Disjoint (regionEnds Λ ⟨o, x⟩) U
  · exact .inl hd
  refine .inr fun y hy => ?_
  obtain ⟨z, hz, hzU⟩ := not_disjoint_iff.mp hd
  cases o with
  | none =>
    simp only [regionEnds, mem_inter, mem_singleton] at hz hy
    rw [hy.1, ← hz.1]
    exact mem_union_left _ hzU
  | some i =>
    simp only [regionEnds, mem_inter, mem_insert, mem_singleton] at hz hy
    rw [mem_union]
    obtain ⟨hy', hyΛ⟩ := hy
    rcases hz.1 with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact .inl hzU
    · exact hnb _ hzU _ hyΛ (torusAdj_step L _ i)
    · exact hnb _ hzU _ hyΛ (torusAdj_step' L _ i)
    · exact .inl hzU

theorem region_site {J : Couplings} {β : ℝ} (hJ : CouplingsBetween J β) (h : Site → ℝ) (η : Site → Bool) :
    SiteDec (isingMeasure Λ J h η) (24 * β) := by
  classical
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  intro O W x hx hxO hxW
  refine dec_of_energy (h4_partition_pos Λ J h η) (fun _ => rfl) (disjoint_singleton_right.mpr hxO)
    (disjoint_singleton_left.mpr hxW) fun τ τ' hτ ρ ρ' => ?_
  simp only [isingEnergy_eq]
  set B₀ : Finset (Σ _ : Option (Fin 3), Site) :=
    (univ.image fun i : Fin 3 => ⟨some i, x⟩) ∪ univ.image fun i : Fin 3 => ⟨some i, x - unitVec i⟩ with hB₀
  have hcard : (B₀.card : ℝ) ≤ 6 := by
    have h1 : B₀.card ≤ 6 := (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    exact_mod_cast h1
  refine (second_difference_le (B₀ := B₀) ?_ (regionTerm Λ J h η) (regionEnds Λ) (fun b _ => regionTerm_dependsOn J h η b)
    (β := β) ?_ (O := O) (fun b hb hb₀ => ?_) hτ ρ ρ').trans ?_
  · intro b hb
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact mem_sigma.mpr ⟨mem_univ _, mem_union_left _ hx⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact mem_sigma.mpr ⟨mem_univ _, mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩)⟩
  · intro b hb σ
    have hterm : ∀ (i : Fin 3) (y : Site), |regionTerm Λ J h η ⟨some i, y⟩ σ| ≤ β := fun i y => by
      simp only [regionTerm]
      rw [h5_abs_term J β hJ]
      exact (hJ y i).2
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact hterm i x
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact hterm i _
  · obtain ⟨o, y⟩ := b
    cases o with
    | none =>
      by_cases hyx : y = x
      · exact .inr fun z hz => by
          simp only [regionEnds, mem_inter, mem_singleton] at hz
          exact mem_union_left _ (mem_singleton.mpr (hz.1.trans hyx))
      · exact .inl (disjoint_singleton_right.mpr fun hh => by
          simp only [regionEnds, mem_inter, mem_singleton] at hh
          exact hyx hh.1.symm)
    | some i =>
      refine .inl (disjoint_singleton_right.mpr fun hxD => hb₀ ?_)
      simp only [regionEnds, mem_inter, mem_insert, mem_singleton] at hxD
      rcases hxD.1 with rfl | hxy
      · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, by rw [hxy, add_sub_cancel_right]⟩)
  · nlinarith

theorem supDist_le_iff {x y : Site} {n : ℕ} : supDist x y ≤ n ↔ ∀ i, |x i - y i| ≤ n := by
  rw [supDist, Finset.sup_le_iff]
  exact ⟨fun h i => by have := h i (mem_univ i); rw [Int.abs_eq_natAbs]; omega,
    fun h i _ => by have := h i; rw [Int.abs_eq_natAbs] at this; omega⟩

theorem lt_supDist_iff {x y : Site} {n : ℕ} : n < supDist x y ↔ ∃ i, (n : ℤ) < |x i - y i| := by
  rw [← not_le, supDist_le_iff]
  push_neg
  rfl

theorem cyc_eq_abs {L : ℕ} {c : ℤ} (h : |c| < L) : cyc (2 * L) c = |c| := by
  have hL : 1 ≤ 2 * L := by have := abs_nonneg c; omega
  rw [cyc, emod_small hL (by push_cast; have := neg_abs_le c; omega) (by push_cast; have := le_abs_self c; omega)]
  push_cast
  rcases abs_cases c with h' | h' <;> split_ifs <;> omega

/-- The Ising law on a region in a box of side `L`, with a decoupling estimate up to the scale `M`. -/
theorem region_latticeLaw {L M : ℕ} (hL : 1 ≤ L) (hM : 50 ≤ M) {a : Site} (hΛ : InBox Λ a L) {J : Couplings} {β : ℝ}
    (hJ : CouplingsBetween J β) (h : Site → ℝ) (η : Site → Bool) {K R : ℝ} (hK : 0 ≤ K) (hR : (M : ℝ) ≤ R)
    (hdec : DecouplingUpTo β 1 1 R K) : LatticeLaw (isingMeasure Λ J h η) (2 * L) M (24 * β) K where
  period := by omega
  scale := hM
  cost₁ := by have := (hJ 0 0).1.trans (hJ 0 0).2; positivity
  cost₂ := hK
  pos := h4_isingMeasure_pos J h η
  sum := h4_isingMeasure_sum Λ J h η
  inj x hx y hy hxy := funext fun i => by
    have h1 := hΛ x hx i
    have h2 := hΛ y hy i
    have h3 := hxy i
    rw [emod_small (by omega) (by push_cast; omega) (by push_cast; omega)] at h3
    push_cast at h3
    split_ifs at h3 <;> omega
  markov := region_markov _ J h η
  site := region_site hJ h η
  patch b hb hbL hbM := by
    intro O P W hP hW hOP hdiam hfar
    have hsmall : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ i, cyc (2 * L) (x i - y i) = |x i - y i| := fun x hx y hy i => by
      refine cyc_eq_abs ?_
      have h1 := hΛ x hx i
      have h2 := hΛ y hy i
      rw [abs_lt]
      omega
    refine dec_of_condLaw (h4_isingMeasure_pos J h η) hP hW hOP fun σ c e hpos => ?_
    have hlaw : condLaw (isingMeasure Λ J h η) (Λ \ O) σ = isingMeasure (Λ ∩ (Λ \ O)) J h (extend σ η) :=
      funext fun ρ => h4_condMeasure_glue _ J h η σ ρ
    rw [hlaw] at hpos ⊢
    refine hdec _ J h _ hJ P (W \ O) (fun x hx => ?_) (fun x hx => ?_) b (by exact_mod_cast hb)
      (le_trans (by exact_mod_cast hbM) hR) (fun x hx y hy => ?_) (fun x hx y hy => ?_) c e hpos
    · exact mem_inter.mpr ⟨hP hx, mem_sdiff.mpr ⟨hP hx, disjoint_right.mp hOP hx⟩⟩
    · exact mem_inter.mpr ⟨hW (mem_sdiff.mp hx).1, mem_sdiff.mpr ⟨hW (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩⟩
    · rw [one_mul]
      exact_mod_cast supDist_le_iff.mpr fun i => (hsmall x (hP hx) y (hP hy) i) ▸ hdiam x hx y hy i
    · rw [one_mul]
      obtain ⟨i, hi⟩ := hfar x hx y (mem_sdiff.mp hy).1
      rw [hsmall x (hP hx) y (hW (mem_sdiff.mp hy).1)] at hi
      have : b < supDist x y := lt_supDist_iff.mpr ⟨i, by omega⟩
      exact_mod_cast this.le

end

end CriticalGlauber
