-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Cut
public import CriticalGlauber.Mix.Energy
public import CriticalGlauber.Proofs.SmallVolume

/-!
# The Ising law on the periodic box: positivity, Markov property, single sites
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {L : ℕ}

theorem mem_torusBox {x : Site} : x ∈ torusBox L ↔ ∀ i, 0 ≤ x i ∧ x i < L := by
  simp [torusBox, Fintype.mem_piFinset]

/-- The representative of a site in `[0, L)³`. -/
def wrap (L : ℕ) (x : Site) : Site := fun i => x i % (L : ℤ)

theorem wrap_mem (hL : 1 ≤ L) (x : Site) : wrap L x ∈ torusBox L :=
  mem_torusBox.mpr fun i => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem wrap_of_mem {x : Site} (hx : x ∈ torusBox L) : wrap L x = x :=
  funext fun i => Int.emod_eq_of_lt (mem_torusBox.mp hx i).1 (mem_torusBox.mp hx i).2

theorem periodic_eq (hL : 1 ≤ L) (σ : Config (torusBox L)) (x : Site) :
    periodic L σ x = σ ⟨wrap L x, wrap_mem hL x⟩ := by
  change (if hx : wrap L x ∈ torusBox L then σ ⟨wrap L x, hx⟩ else true) = _
  exact dif_pos (wrap_mem hL x)

theorem periodic_of_mem (hL : 1 ≤ L) (σ : Config (torusBox L)) (x : torusBox L) : periodic L σ x = σ x := by
  rw [periodic_eq hL]
  congr 1
  exact Subtype.ext (wrap_of_mem x.property)

/-- The weights of the bonds and of the field, as one family of terms. -/
def torusTerm (L : ℕ) (J : Couplings) (h : Site → ℝ) (b : Σ _ : Option (Fin 3), Site) (σ : Config (torusBox L)) : ℝ :=
  match b with
  | ⟨none, x⟩ => h x * spin (periodic L σ x)
  | ⟨some i, x⟩ => J x i * spin (periodic L σ x) * spin (periodic L σ (x + unitVec i))

/-- The sites of a term. -/
def torusEnds (L : ℕ) (b : Σ _ : Option (Fin 3), Site) : Finset Site :=
  match b with
  | ⟨none, x⟩ => {wrap L x}
  | ⟨some i, x⟩ => {wrap L x, wrap L (x + unitVec i)}

/-- All terms. -/
def torusTerms (L : ℕ) : Finset (Σ _ : Option (Fin 3), Site) := univ.sigma fun _ => torusBox L

theorem torusEnergy_eq (J : Couplings) (h : Site → ℝ) (σ : Config (torusBox L)) :
    torusEnergy L J h σ = ∑ b ∈ torusTerms L, torusTerm L J h b σ := by
  rw [torusTerms, sum_sigma, Fintype.sum_option, add_comm]
  rfl

theorem torusTerm_dependsOn (hL : 1 ≤ L) (J : Couplings) (h : Site → ℝ) (b : Σ _ : Option (Fin 3), Site) :
    DependsOn (torusEnds L b) (torusTerm L J h b) := fun σ τ hστ => by
  obtain ⟨o, x⟩ := b
  cases o with
  | none =>
    simp only [torusTerm, periodic_eq hL]
    rw [hστ ⟨wrap L x, wrap_mem hL x⟩ (by simp [torusEnds])]
  | some i =>
    simp only [torusTerm, periodic_eq hL]
    rw [hστ ⟨wrap L x, wrap_mem hL x⟩ (by simp [torusEnds]), hστ ⟨wrap L (x + unitVec i), wrap_mem hL _⟩ (by simp [torusEnds])]

theorem torusPartition_pos (J : Couplings) (h : Site → ℝ) : 0 < ∑ τ : Config (torusBox L), Real.exp (torusEnergy L J h τ) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem torusMeasure_pos (J : Couplings) (h : Site → ℝ) (σ : Config (torusBox L)) : 0 < torusMeasure L J h σ :=
  div_pos (Real.exp_pos _) (torusPartition_pos J h)

theorem torusMeasure_sum (J : Couplings) (h : Site → ℝ) : ∑ σ, torusMeasure L J h σ = 1 := by
  unfold torusMeasure
  rw [← sum_div, div_self (torusPartition_pos J h).ne']

theorem torusBox_inj {x y : Site} (hx : x ∈ torusBox L) (hy : y ∈ torusBox L) (h : ∀ i, (x i - y i) % (L : ℤ) = 0) : x = y := by
  rw [← wrap_of_mem hx, ← wrap_of_mem hy]
  funext i
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (h i)

theorem wrap_unit_sub (x : Site) (i j : Fin 3) :
    (wrap L (x + unitVec i) j - wrap L x j - unitVec i j) % (L : ℤ) = 0 := by
  refine Int.emod_eq_zero_of_dvd ⟨x j / L - (x j + unitVec i j) / L, ?_⟩
  simp only [wrap, Pi.add_apply]
  rw [Int.emod_def, Int.emod_def]
  ring

theorem torusAdj_unit (x : Site) (i : Fin 3) : TorusAdj L (wrap L x) (wrap L (x + unitVec i)) :=
  ⟨i, fun j hj => by simpa [unitVec, hj] using wrap_unit_sub (L := L) x i j, .inl (by simpa [unitVec] using wrap_unit_sub (L := L) x i i)⟩

theorem TorusAdj.symm {x y : Site} (h : TorusAdj L x y) : TorusAdj L y x := by
  obtain ⟨i, h1, h2⟩ := h
  refine ⟨i, fun j hj => ?_, ?_⟩
  · rw [← neg_sub]
    exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero (h1 j hj)))
  · rcases h2 with h2 | h2
    · refine .inr ?_
      rw [show x i - y i + 1 = -(y i - x i - 1) by ring]
      exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h2))
    · refine .inl ?_
      rw [show x i - y i - 1 = -(y i - x i + 1) by ring]
      exact Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h2))

/-- The Markov property of the periodic box. -/
theorem torus_markov (hL : 1 ≤ L) (J : Couplings) (h : Site → ℝ) : MarkovDec (torusMeasure L J h) L := by
  classical
  intro O U W _ hOU hUW hnb
  refine dec_of_energy (torusPartition_pos J h) (fun _ => rfl) hOU hUW fun τ τ' hτ ρ ρ' => ?_
  simp only [torusEnergy_eq]
  refine (second_difference_le (empty_subset _) (torusTerm L J h) (torusEnds L) (fun b _ => torusTerm_dependsOn hL J h b)
    (β := 0) (fun b hb => absurd hb (notMem_empty b)) (O := O) (fun b _ _ => ?_) hτ ρ ρ').trans (by simp)
  obtain ⟨o, x⟩ := b
  by_cases hd : Disjoint (torusEnds L ⟨o, x⟩) U
  · exact .inl hd
  refine .inr ?_
  obtain ⟨z, hz, hzU⟩ := not_disjoint_iff.mp hd
  cases o with
  | none =>
    simp only [torusEnds, mem_singleton] at hz ⊢
    rw [singleton_subset_iff, ← hz]
    exact mem_union_left _ hzU
  | some i =>
    simp only [torusEnds, mem_insert, mem_singleton] at hz ⊢
    rw [insert_subset_iff, singleton_subset_iff, mem_union, mem_union]
    rcases hz with rfl | rfl
    · exact ⟨.inl hzU, hnb _ hzU _ (wrap_mem hL _) (torusAdj_unit x i)⟩
    · exact ⟨hnb _ hzU _ (wrap_mem hL _) (torusAdj_unit x i).symm, .inl hzU⟩

theorem abs_spin_eq (b : Bool) : |spin b| = 1 := h5_abs_spin b

/-- The cost of a single site in the periodic box. -/
theorem torus_site (hL : 1 ≤ L) {J : Couplings} {β : ℝ} (hJ : CouplingsBetween J β) (h : Site → ℝ) :
    SiteDec (torusMeasure L J h) (24 * β) := by
  classical
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  intro O W x hx hxO hxW
  have hOU : Disjoint O {x} := disjoint_singleton_right.mpr hxO
  refine dec_of_energy (torusPartition_pos J h) (fun _ => rfl) hOU (disjoint_singleton_left.mpr hxW) fun τ τ' hτ ρ ρ' => ?_
  simp only [torusEnergy_eq]
  set B₀ : Finset (Σ _ : Option (Fin 3), Site) :=
    (univ.image fun i : Fin 3 => ⟨some i, x⟩) ∪ univ.image fun i : Fin 3 => ⟨some i, wrap L (x - unitVec i)⟩ with hB₀
  have hcard : (B₀.card : ℝ) ≤ 6 := by
    have h1 : B₀.card ≤ 6 := (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    exact_mod_cast h1
  refine (second_difference_le (B₀ := B₀) ?_ (torusTerm L J h) (torusEnds L) (fun b _ => torusTerm_dependsOn hL J h b)
    (β := β) ?_ (O := O) (fun b hb hb₀ => ?_) hτ ρ ρ').trans ?_
  · intro b hb
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact mem_sigma.mpr ⟨mem_univ _, hx⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact mem_sigma.mpr ⟨mem_univ _, wrap_mem hL _⟩
  · intro b hb σ
    have hterm : ∀ (i : Fin 3) (y : Site), |torusTerm L J h ⟨some i, y⟩ σ| ≤ β := fun i y => by
      simp only [torusTerm]
      rw [abs_mul, abs_mul, abs_spin_eq, abs_spin_eq, mul_one, mul_one, abs_of_nonneg (hJ y i).1]
      exact (hJ y i).2
    rcases mem_union.mp hb with hb | hb
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact hterm i x
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact hterm i _
  · obtain ⟨o, y⟩ := b
    have hy : y ∈ torusBox L := (mem_sigma.mp hb).2
    cases o with
    | none =>
      simp only [torusEnds, wrap_of_mem hy]
      by_cases hyx : y = x
      · exact .inr (by rw [hyx]; exact subset_union_left)
      · exact .inl (disjoint_singleton.mpr hyx)
    | some i =>
      refine .inl (disjoint_singleton_right.mpr fun hxD => hb₀ ?_)
      simp only [torusEnds, mem_insert, mem_singleton, wrap_of_mem hy] at hxD
      rcases hxD with rfl | hxy
      · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩)
      · refine mem_union_right _ (mem_image.mpr ⟨i, mem_univ i, ?_⟩)
        congr 1
        refine torusBox_inj (wrap_mem hL _) hy fun j => ?_
        refine Int.emod_eq_zero_of_dvd ⟨-((y j + unitVec i j) / L) - (x j - unitVec i j) / L, ?_⟩
        have hxj : x j = (y j + unitVec i j) % (L : ℤ) := congrFun hxy j
        simp only [wrap, Pi.sub_apply]
        have e1 := Int.emod_add_mul_ediv (y j + unitVec i j) L
        have e2 := Int.emod_add_mul_ediv (x j - unitVec i j) L
        linear_combination e2 + e1 + hxj
  · nlinarith

end

end CriticalGlauber
