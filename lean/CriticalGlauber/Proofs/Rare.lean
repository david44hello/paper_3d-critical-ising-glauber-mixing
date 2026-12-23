-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-! # Rare spins and a uniform warm start

A singleton and any subset of its complement satisfy Huang's separation
hypothesis at scale one. In particular the probability of a sign after a
heat-bath update is at most a fixed multiple of its marginal probability.
In the other direction, revealing one spin at a time bounds the equilibrium
weight of every configuration that avoids rare signs. -/

def cylinder (μ : Config Λ → ℝ) (S : Finset Site) (σ : Config Λ) : ℝ :=
  marginalProb μ S (extend σ (fun _ => false))

theorem cylinder_eq (μ : Config Λ → ℝ) (S : Finset Site) (σ : Config Λ) :
    cylinder μ S σ = ∑ τ ∈ univ.filter
      (fun τ : Config Λ => ∀ x : Λ, (x : Site) ∈ S → τ x = σ x), μ τ := by
  unfold cylinder marginalProb
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and]
  have h (x : Λ) : extend σ (fun _ => false) x = σ x := by simp [extend, x.property]
  simp_rw [h]

theorem cylinder_pos {μ : Config Λ → ℝ} (hμ : ∀ τ, 0 < μ τ) (S : Finset Site) (σ : Config Λ) :
    0 < cylinder μ S σ := by
  rw [cylinder_eq]
  exact sum_pos (fun τ _ => hμ τ) ⟨σ, mem_filter.mpr ⟨mem_univ _, fun _ _ => rfl⟩⟩

theorem cylinder_full (μ : Config Λ → ℝ) (σ : Config Λ) : cylinder μ Λ σ = μ σ := by
  rw [cylinder_eq]
  have he : (univ.filter (fun τ : Config Λ => ∀ x : Λ, (x : Site) ∈ Λ → τ x = σ x)) = {σ} := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hh => funext fun x => hh x x.property, by rintro rfl; exact fun _ _ => rfl⟩
  rw [he, sum_singleton]

theorem cylinder_insert (μ : Config Λ → ℝ) (S : Finset Site) (x : Site) (σ : Config Λ) :
    cylinder μ (insert x S) σ = jointProb μ {x} S (extend σ (fun _ => false))
      (extend σ (fun _ => false)) := by
  unfold cylinder marginalProb jointProb
  congr 1
  ext τ
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun hh => ⟨fun y hy => hh y (.inl hy), fun y hy => hh y (.inr hy)⟩,
    fun hh y hy => hy.elim (hh.1 y) (hh.2 y)⟩

/-- Revealing one additional spin changes the mass by its marginal
probability, up to a uniform multiplicative factor. -/
def RevealBound (μ : Config Λ → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ Λ, ∀ S ⊆ Λ, x ∉ S → ∀ σ : Config Λ,
    Real.exp (-K) * (cylinder μ {x} σ * cylinder μ S σ) ≤ cylinder μ (insert x S) σ ∧
    cylinder μ (insert x S) σ ≤ Real.exp K * (cylinder μ {x} σ * cylinder μ S σ)

theorem reveal_bound {βc : ℝ} (hH : HuangDecoupling βc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool),
      CouplingsBetween J βc → RevealBound (isingMeasure Λ J h η) K := by
  obtain ⟨K,hK⟩ := hH 1 1 zero_lt_one le_rfl
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro Λ J h η hJ x hx S hS hxS σ
  let μ := isingMeasure Λ J h η
  have hμ : ∀ τ, 0 < μ τ := fun τ => h4_isingMeasure_pos J h η τ
  have hp := cylinder_pos hμ (insert x S) σ
  have hd : ∀ y ∈ ({x} : Finset Site), ∀ z ∈ ({x} : Finset Site), (supDist y z : ℝ) ≤ 1 * 1 := by
    simp [supDist]
  have hs : ∀ y ∈ ({x} : Finset Site), ∀ z ∈ S, (1 : ℝ) * 1 ≤ supDist y z := by
    intro y hy z hz
    obtain rfl := mem_singleton.mp hy
    have hn : y ≠ z := by rintro rfl; exact hxS hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    have hdist : (y i - z i).natAbs ≤ supDist y z :=
      le_sup (f := fun j => (y j - z j).natAbs) (mem_univ i)
    rw [one_mul]
    exact_mod_cast (by omega : 1 ≤ supDist y z)
  have hl : |Real.log (cylinder μ (insert x S) σ /
      (cylinder μ {x} σ * cylinder μ S σ))| ≤ max K 0 := by
    rw [cylinder_insert] at hp ⊢
    exact le_trans (hK Λ J h η hJ {x} S (singleton_subset_iff.mpr hx) hS 1 le_rfl hd hs _ _ hp)
      (le_max_left _ _)
  have hprod := mul_pos (cylinder_pos hμ {x} σ) (cylinder_pos hμ S σ)
  have hdiv := div_pos hp hprod
  obtain ⟨hl, hu⟩ := abs_le.mp hl
  exact ⟨(le_div_iff₀ hprod).mp ((Real.le_log_iff_exp_le hdiv).mp hl),
    (div_le_iff₀ hprod).mp ((Real.log_le_iff_le_exp hdiv).mp hu)⟩

variable {μ : Config Λ → ℝ} {K : ℝ}

/-- The conditional probability of the current sign. -/
theorem reveal_resample (hμ : ∀ τ, 0 < μ τ) (hd : RevealBound μ K)
    (x : Site) (hx : x ∈ Λ) (σ : Config Λ) :
    condMeasure μ {x} σ σ ≤ Real.exp K * cylinder μ {x} σ := by
  have hu := (hd x hx (Λ.erase x) (erase_subset _ _) (notMem_erase _ _) σ).2
  rw [insert_erase hx, cylinder_full, ← mul_assoc] at hu
  have hh : cylinder μ (Λ.erase x) σ = ∑ ρ ∈ fiber {x} σ, μ ρ := by
    rw [cylinder_eq]
    congr 1
    ext τ
    simp only [mem_filter, mem_univ, true_and, mem_erase, h4_mem_fiber_iff, mem_singleton]
    exact ⟨fun he y hy => he y ⟨hy,y.property⟩, fun he y hy => he y hy.1⟩
  rw [hh] at hu
  rw [condMeasure, ite_eq_left (h2_self_mem_fiber _ _)]
  exact (div_le_iff₀ (fiber_mass_pos hμ {x} σ)).mpr hu

theorem atom_lower (hμ : ∀ τ, 0 < μ τ) (h1 : ∑ τ, μ τ = 1) (hd : RevealBound μ K)
    (σ : Config Λ) (r : ℝ) (hgood : ∀ x ∈ Λ, Real.exp (-r) ≤ cylinder μ {x} σ) :
    Real.exp (-((K + r) * Λ.card)) ≤ μ σ := by
  suffices ∀ S ⊆ Λ, Real.exp (-((K + r) * S.card)) ≤ cylinder μ S σ by
    simpa only [cylinder_full] using this Λ Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [cylinder_eq, h1]
  | @insert x S hx ih =>
    intro hsub
    obtain ⟨hxΛ,hS⟩ := insert_subset_iff.mp hsub
    refine le_trans ?_ (hd x hxΛ S hS hx σ).1
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      show -( (K+r) * ((S.card : ℝ) + 1)) = -K + (-r + -((K+r)*S.card)) by ring,
      Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hgood x hxΛ) (ih hS)
      (Real.exp_pos _).le (cylinder_pos hμ {x} σ).le) (Real.exp_pos _).le


/-- Indicator of a rare value of the spin at `x`. -/
def rareAt (μ : Config Λ → ℝ) (r : ℝ) (x : Site) (σ : Config Λ) : ℝ :=
  if cylinder μ {x} σ < Real.exp (-r) then 1 else 0

def rareCount (μ : Config Λ → ℝ) (r : ℝ) (σ : Config Λ) : ℝ :=
  ∑ x ∈ Λ, rareAt μ r x σ

theorem rareAt_nonneg (μ : Config Λ → ℝ) (r : ℝ) (x : Site) (σ : Config Λ) :
    0 ≤ rareAt μ r x σ := by unfold rareAt; split <;> simp

theorem rareCount_bounds (μ : Config Λ → ℝ) (r : ℝ) (σ : Config Λ) :
    0 ≤ rareCount μ r σ ∧ rareCount μ r σ ≤ Λ.card := by
  refine ⟨sum_nonneg (fun x _ => rareAt_nonneg μ r x σ), ?_⟩
  calc
    _ ≤ ∑ _ ∈ Λ, (1 : ℝ) := sum_le_sum fun _ _ => by unfold rareAt; split <;> simp
    _ = _ := by simp

theorem rareCount_or_good (μ : Config Λ → ℝ) (r : ℝ) (σ : Config Λ) :
    1 ≤ rareCount μ r σ ∨ ∀ x ∈ Λ, Real.exp (-r) ≤ cylinder μ {x} σ := by
  by_cases h : ∀ x ∈ Λ, Real.exp (-r) ≤ cylinder μ {x} σ
  · exact Or.inr h
  push Not at h
  obtain ⟨x,hx,hr⟩ := h
  left
  have he : rareAt μ r x σ = 1 := ite_eq_left hr
  rw [← he]
  exact single_le_sum (f := fun y => rareAt μ r y σ) (fun y _ => rareAt_nonneg μ r y σ) hx

theorem fiber_two (x : Site) (hx : x ∈ Λ) (σ : Config Λ) : (fiber {x} σ).card ≤ 2 := by
  let z : Λ := ⟨x,hx⟩
  have hi : Set.InjOn (fun τ : Config Λ => τ z) (fiber {x} σ) := by
    intro τ ht ρ hr he
    funext y
    by_cases hy : y.val = x
    · have heq : y = z := Subtype.ext hy
      rw [heq]
      exact he
    · have hn : y.val ∉ ({x} : Finset Site) := by simpa
      exact ((h4_mem_fiber_iff _ _ _).mp ht y hn).trans ((h4_mem_fiber_iff _ _ _).mp hr y hn).symm
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

theorem rareAt_resample (hμ : ∀ τ, 0 < μ τ) (hd : RevealBound μ K)
    (r : ℝ) (x : Site) (hx : x ∈ Λ) (σ : Config Λ) :
    expect (condMeasure μ {x} σ) (rareAt μ r x) ≤ 2 * Real.exp (K-r) := by
  unfold expect
  rw [← sum_subset (subset_univ (fiber {x} σ)) (fun τ _ ht => by
    rw [h2_condMeasure_of_not_mem μ ht, zero_mul])]
  calc
    _ ≤ ∑ _ ∈ fiber {x} σ, Real.exp (K-r) := by
      refine sum_le_sum fun τ ht => ?_
      rw [← h2_condMeasure_eq μ ht]
      unfold rareAt
      split
      · rename_i hrare
        rw [mul_one, sub_eq_add_neg, Real.exp_add]
        exact (reveal_resample hμ hd x hx τ).trans
          (mul_le_mul_of_nonneg_left hrare.le (Real.exp_pos _).le)
      · rw [mul_zero]
        exact (Real.exp_pos _).le
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_two x hx σ) (Real.exp_pos _).le

theorem rareAt_unchanged (hμ : ∀ τ, 0 < μ τ) (r : ℝ) {x y : Site} (hxy : y ≠ x)
    (σ : Config Λ) : expect (condMeasure μ {x} σ) (rareAt μ r y) = rareAt μ r y σ := by
  have he (τ : Config Λ) (ht : τ ∈ fiber {x} σ) : cylinder μ {y} τ = cylinder μ {y} σ := by
    rw [cylinder_eq, cylinder_eq]
    congr 1
    ext ρ
    have heq (z : Λ) (hz : z.val ∈ ({y} : Finset Site)) : τ z = σ z :=
      (h4_mem_fiber_iff _ _ _).mp ht z (by simpa [mem_singleton.mp hz] using hxy)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h z hz => (h z hz).trans (heq z hz),
      fun h z hz => (h z hz).trans (heq z hz).symm⟩
  refine (h2_sum_congr_fiber μ {x} σ (g := rareAt μ r y) (g' := fun _ => rareAt μ r y σ)
    (fun τ ht => by unfold rareAt; rw [he τ ht])).trans ?_
  rw [← sum_mul, h2_sum_condMeasure μ hμ, one_mul]

theorem rareCount_resample (hμ : ∀ τ, 0 < μ τ) (hd : RevealBound μ K)
    (r : ℝ) (x : Site) (hx : x ∈ Λ) (σ : Config Λ) :
    expect (condMeasure μ {x} σ) (rareCount μ r) ≤
      rareCount μ r σ - rareAt μ r x σ + 2 * Real.exp (K-r) := by
  have he : expect (condMeasure μ {x} σ) (rareCount μ r) =
      ∑ y ∈ Λ, expect (condMeasure μ {x} σ) (rareAt μ r y) := by
    simp only [expect, rareCount, mul_sum]
    rw [sum_comm]
  rw [he, rareCount, ← sum_erase_add _ _ hx, ← sum_erase_add Λ (fun y => rareAt μ r y σ) hx,
    add_sub_cancel_right]
  exact add_le_add (le_of_eq (sum_congr rfl fun y hy =>
    rareAt_unchanged hμ r (mem_erase.mp hy).1 σ)) (rareAt_resample hμ hd r x hx σ)

end

end CriticalGlauber
