-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import CriticalGlauber.Ising.Lattice.Exterior

/-!
# The energy with a coupling for each bond and the energy with a boundary field

`isingEnergy` counts each bond `{x, x + e_i}` that meets `Λ` once.  `interaction` counts the bonds inside `Λ` twice with the
factor `1 / 2`, and the bonds that leave `Λ` through `boundaryField`.  For the same coupling on all bonds the two agree.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

theorem unitVec_injective : Function.Injective unitVec := fun i j h => by
  by_contra hne
  have h1 := congrFun h i
  simp [unitVec, Pi.single_eq_of_ne hne] at h1

theorem adjacent_iff (y v : Site) :
    CriticalGlauber.Ising.Adjacent y v ↔ ∃ i, v = y + unitVec i ∨ v = y - unitVec i := by
  constructor
  · intro h
    have h1 : |y 0 - v 0| + |y 1 - v 1| + |y 2 - v 2| = 1 := by
      have h2 : ∑ i, |y i - v i| = 1 := h
      rwa [Fin.sum_univ_three] at h2
    have key : (v 0 = y 0 + 1 ∧ v 1 = y 1 ∧ v 2 = y 2) ∨ (v 0 = y 0 - 1 ∧ v 1 = y 1 ∧ v 2 = y 2) ∨
        (v 0 = y 0 ∧ v 1 = y 1 + 1 ∧ v 2 = y 2) ∨ (v 0 = y 0 ∧ v 1 = y 1 - 1 ∧ v 2 = y 2) ∨
        (v 0 = y 0 ∧ v 1 = y 1 ∧ v 2 = y 2 + 1) ∨ (v 0 = y 0 ∧ v 1 = y 1 ∧ v 2 = y 2 - 1) := by
      rcases abs_cases (y 0 - v 0) with h0 | h0 <;> rcases abs_cases (y 1 - v 1) with h2 | h2 <;>
        rcases abs_cases (y 2 - v 2) with h3 | h3 <;> omega
    rcases key with h | h | h | h | h | h
    · exact ⟨0, Or.inl (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
    · exact ⟨0, Or.inr (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
    · exact ⟨1, Or.inl (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
    · exact ⟨1, Or.inr (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
    · exact ⟨2, Or.inl (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
    · exact ⟨2, Or.inr (funext fun j => by fin_cases j <;> simp [unitVec, h])⟩
  · have hone : ∀ i, ∑ j, |unitVec i j| = 1 := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [unitVec, Pi.single_eq_of_ne hj]) (by simp)]
      simp [unitVec]
    rintro ⟨i, rfl | rfl⟩
    · simpa [CriticalGlauber.Ising.Adjacent] using hone i
    · simpa [CriticalGlauber.Ising.Adjacent] using hone i

/-- The six neighbours of a site. -/
theorem sum_neighbours (y : Site) (f : Site → ℝ) :
    ∑ v ∈ CriticalGlauber.Ising.neighbours y, f v = ∑ i, (f (y + unitVec i) + f (y - unitVec i)) := by
  have hset : CriticalGlauber.Ising.neighbours y
      = univ.image (fun i => y + unitVec i) ∪ univ.image fun i => y - unitVec i := by
    ext v
    rw [CriticalGlauber.Ising.mem_neighbours, adjacent_iff]
    simp only [mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, h | h⟩
      · exact Or.inl ⟨i, h.symm⟩
      · exact Or.inr ⟨i, h.symm⟩
    · rintro (⟨i, h⟩ | ⟨i, h⟩)
      · exact ⟨i, Or.inl h.symm⟩
      · exact ⟨i, Or.inr h.symm⟩
  have hdisj : Disjoint (univ.image fun i => y + unitVec i) (univ.image fun i => y - unitVec i) := by
    rw [Finset.disjoint_left]
    simp only [mem_image, mem_univ, true_and]
    rintro v ⟨i, rfl⟩ ⟨j, h⟩
    have h1 := congrFun h i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same] at h1
      omega
    · simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same, Pi.single_eq_of_ne hij] at h1
      omega
  rw [hset, sum_union hdisj, sum_image fun i _ j _ h => unitVec_injective (add_left_cancel h),
    sum_image fun i _ j _ h => unitVec_injective (sub_right_injective h), sum_add_distrib]

/-- The sum over the bonds inside `Λ`, each once. -/
noncomputable def insideSum (Λ : Finset Site) (s : Site → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ x ∈ Λ, if x + unitVec i ∈ Λ then s x * s (x + unitVec i) else 0

theorem sum_backward (Λ : Finset Site) (s : Site → ℝ) (i : Fin 3) :
    ∑ x ∈ Λ, (if x - unitVec i ∈ Λ then s x * s (x - unitVec i) else 0)
      = ∑ x ∈ Λ, if x + unitVec i ∈ Λ then s x * s (x + unitVec i) else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun x => x - unitVec i) (fun x => x + unitVec i) ?_ ?_ ?_ ?_ ?_
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.2, by rw [sub_add_cancel]; exact hx.1⟩
  · intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.2, by rw [add_sub_cancel_right]; exact hx.1⟩
  · intro x _; exact sub_add_cancel _ _
  · intro x _; exact add_sub_cancel_right _ _
  · intro x _; rw [sub_add_cancel, mul_comm]

/-- The double sum over ordered pairs counts each bond inside `Λ` twice. -/
theorem sum_neighbours_inside (Λ : Finset Site) (s : Site → ℝ) :
    ∑ y ∈ Λ, ∑ v ∈ CriticalGlauber.Ising.neighbours y, (if v ∈ Λ then s y * s v else 0) = 2 * insideSum Λ s := by
  simp only [sum_neighbours]
  rw [sum_comm, insideSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib, sum_backward]
  ring

theorem sum_coupling (β : ℝ) (Λ : Finset Site) (s : Site → ℝ) :
    ∑ y ∈ Λ, ∑ v ∈ Λ, CriticalGlauber.Ising.coupling β y v * (s y * s v) = β * (2 * insideSum Λ s) := by
  rw [← sum_neighbours_inside, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter, mul_sum]
  simp only [CriticalGlauber.Ising.coupling, ite_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  rw [mem_filter, mem_filter, CriticalGlauber.Ising.mem_neighbours, and_comm]

/-- The sum over the bonds that meet `Λ`, in terms of the neighbours. -/
theorem sum_edgeBases (Λ : Finset Site) (s : Site → ℝ) :
    ∑ i : Fin 3, ∑ x ∈ edgeBases Λ i, s x * s (x + unitVec i)
      = ∑ y ∈ Λ, ∑ v ∈ CriticalGlauber.Ising.neighbours y, s y * s v - insideSum Λ s := by
  simp only [sum_neighbours]
  rw [sum_comm, insideSum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_union_inter (s₁ := Λ) (s₂ := Λ.image fun y => y - unitVec i) (f := fun x => s x * s (x + unitVec i))
  have himage : ∑ x ∈ Λ.image (fun y => y - unitVec i), s x * s (x + unitVec i) = ∑ y ∈ Λ, s y * s (y - unitVec i) := by
    rw [sum_image fun a _ b _ hab => sub_left_injective hab]
    exact sum_congr rfl fun y _ => by rw [sub_add_cancel, mul_comm]
  have hinter : Λ ∩ Λ.image (fun y => y - unitVec i) = Λ.filter fun x => x + unitVec i ∈ Λ := by
    ext x
    simp only [mem_inter, mem_image, mem_filter]
    refine and_congr_right fun _ => ⟨?_, fun hx => ⟨_, hx, add_sub_cancel_right _ _⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [sub_add_cancel]
  rw [himage, hinter, sum_filter] at h
  rw [sum_add_distrib, edgeBases]
  linarith

theorem spin_eq (b : Bool) : spin b = CriticalGlauber.Ising.spin b := rfl

theorem interaction_eq (β : ℝ) (Λ : Finset Site) (k s : Site → ℝ) (σ : Config Λ)
    (hs : ∀ u : Λ, CriticalGlauber.Ising.spin (σ u) = s u) :
    CriticalGlauber.Ising.interaction (fun u v : Λ => CriticalGlauber.Ising.coupling β u v) (fun u : Λ => k u) σ
      = β * insideSum Λ s + ∑ x ∈ Λ, k x * s x := by
  have h := sum_coupling β Λ s
  rw [CriticalGlauber.Ising.interaction]
  simp only [hs]
  rw [sum_coe_sort Λ fun u => k u * s u,
    sum_coe_sort Λ fun u => ∑ v : Λ, CriticalGlauber.Ising.coupling β u v * (s u * s v),
    sum_congr rfl fun u _ => sum_coe_sort Λ fun v => CriticalGlauber.Ising.coupling β u v * (s u * s v), h]
  ring

/-- For the same coupling on all bonds the boundary condition is a field on the sites next to the boundary. -/
theorem isingEnergy_uniform (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    isingEnergy Λ (uniform β) g η σ
      = CriticalGlauber.Ising.interaction (fun u v : Λ => CriticalGlauber.Ising.coupling β u v)
          (fun u : Λ => g u + CriticalGlauber.Ising.boundaryField β Λ (fun y => CriticalGlauber.Ising.spin (η y)) u) σ := by
  set s : Site → ℝ := fun x => spin (extend σ η x) with hs
  have hin : ∀ u : Λ, CriticalGlauber.Ising.spin (σ u) = s u := fun u => by simp [hs, extend, u.2, spin_eq]
  have hbound : ∀ y ∈ Λ, CriticalGlauber.Ising.boundaryField β Λ (fun y => CriticalGlauber.Ising.spin (η y)) y * s y
      = β * (∑ v ∈ CriticalGlauber.Ising.neighbours y, s y * s v
        - ∑ v ∈ CriticalGlauber.Ising.neighbours y, if v ∈ Λ then s y * s v else 0) := fun y _ => by
    rw [CriticalGlauber.Ising.boundaryField, ← sum_sub_distrib, mul_assoc, sum_mul, sdiff_eq_filter, sum_filter]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ Λ
    · simp [hv]
    · simp [hv, hs, extend, spin_eq, mul_comm]
  rw [interaction_eq β Λ (fun u => g u + CriticalGlauber.Ising.boundaryField β Λ (fun y => CriticalGlauber.Ising.spin (η y)) u) s σ hin,
    isingEnergy]
  simp only [uniform, mul_assoc, ← mul_sum, add_mul, sum_add_distrib]
  change β * ∑ i : Fin 3, ∑ x ∈ edgeBases Λ i, s x * s (x + unitVec i) + ∑ x ∈ Λ, g x * s x = _
  rw [sum_congr rfl hbound, ← mul_sum, sum_sub_distrib, sum_neighbours_inside, sum_edgeBases]
  ring

/-- The energy with a free boundary. -/
theorem isingEnergy_inside (β : ℝ) (Λ : Finset Site) (g : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    isingEnergy Λ (inside β Λ) g η σ
      = CriticalGlauber.Ising.interaction (fun u v : Λ => CriticalGlauber.Ising.coupling β u v) (fun u : Λ => g u) σ := by
  set s : Site → ℝ := fun x => spin (extend σ η x) with hs
  have hin : ∀ u : Λ, CriticalGlauber.Ising.spin (σ u) = s u := fun u => by simp [hs, extend, u.2, spin_eq]
  rw [interaction_eq β Λ g s σ hin, isingEnergy, insideSum, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  symm
  refine (sum_congr rfl fun x hx => ?_).trans (sum_subset (show Λ ⊆ edgeBases Λ i from subset_union_left) fun x _ hx => ?_)
  · change _ = inside β Λ x i * s x * s (x + unitVec i)
    by_cases h : x + unitVec i ∈ Λ <;> simp [inside, hx, h, mul_assoc]
  · simp [inside, hx]

end CriticalGlauber
