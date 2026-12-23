-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ Γ : Finset Site}

/-- A rectangular container parameterized by the sum of its side lengths. -/
def InRectangle (Λ : Finset Site) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ (a : Site) (s : Fin 3 → ℕ), (∑ i, s i) = n ∧
    ∀ x ∈ Λ, ∀ i, a i ≤ x i ∧ x i < a i + s i

theorem box_rectangle (a : Site) (L : ℕ) (hL : 2 ≤ L) (hΛ : InBox Λ a L) :
    InRectangle Λ (3 * L) := by
  refine ⟨by omega, a, fun _ => L, ?_, hΛ⟩
  simp

/-- A split at scale `ℓ`. The two children cost at most 11/12 of the old
sum of side lengths. This includes cuts at the smallest nontrivial scales. -/
structure Cut (Λ : Finset Site) (n : ℕ) where
  left : Finset Site
  right : Finset Site
  cover : Λ ⊆ left ∪ right
  scale : ℕ
  scale_pos : 1 ≤ scale
  diameter : ∀ x ∈ Λ \ right, ∀ y ∈ Λ \ right, supDist x y ≤ scale
  separation : ∀ x ∈ Λ \ right, ∀ y ∈ Λ \ left, scale ≤ 4 * supDist x y
  size : ℕ
  smaller : size < n
  shrink : 12 * size ≤ 11 * n
  left_rect : InRectangle (Λ ∩ left) size
  right_rect : InRectangle (Λ ∩ right) size

theorem rectangle_cut {n : ℕ} (hrect : InRectangle Λ n) (hlarge : 1 < Λ.card) :
    Nonempty (Cut Λ n) := by
  obtain ⟨_, a, s, rfl, hs⟩ := hrect
  obtain ⟨i, _, hi⟩ := exists_max_image univ s univ_nonempty
  have hmax : ∀ j, s j ≤ s i := fun j => hi j (mem_univ j)
  have hlong : 2 ≤ s i := by
    by_contra! hshort
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlarge
    apply hxy
    funext j
    have := hmax j
    have hxj := hs x hx j
    have hyj := hs y hy j
    omega
  have hsum : ∑ j, s j ≤ 3 * s i := by
    simpa using sum_le_sum (s := univ) (fun j _ => hmax j)
  have hle : s i ≤ ∑ j, s j :=
    single_le_sum (f := s) (fun j _ => Nat.zero_le _) (mem_univ i)
  let t := (s i + 3) / 4
  let A := Λ.filter fun x => x i < a i + (s i - t : ℕ)
  let B := Λ.filter fun x => a i + t ≤ x i
  let s' := Function.update s i (s i - t)
  have hsum' : (∑ j, s' j) = (∑ j, s j) - t := by
    have he : (∑ j, s' j) + t = ∑ j, s j := by
      calc
        _ = ∑ j, (s' j + if j = i then t else 0) := by rw [sum_add_distrib]; simp
        _ = _ := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j = i
          · subst j
            simp [s', t]
            omega
          · simp [s', hj]
    omega
  refine ⟨⟨A, B, ?_, s i, by omega, ?_, ?_, (∑ j, s j) - t, by unfold t; omega,
    by unfold t; omega, ?_, ?_⟩⟩
  · intro x hx
    simp only [A, B, mem_union, mem_filter, hx, true_and]
    unfold t
    omega
  · intro x hx y hy
    apply Finset.sup_le
    intro j _
    have hxj := hs x (mem_sdiff.mp hx).1 j
    have hyj := hs y (mem_sdiff.mp hy).1 j
    have := hmax j
    omega
  · intro x hx y hy
    obtain ⟨hxΛ, hxB⟩ := mem_sdiff.mp hx
    obtain ⟨hyΛ, hyA⟩ := mem_sdiff.mp hy
    simp only [B, A, mem_filter, hxΛ, hyΛ, true_and] at hxB hyA
    have hd : (x i - y i).natAbs ≤ supDist x y :=
      le_sup (f := fun j => (x j - y j).natAbs) (mem_univ i)
    unfold t at hxB hyA
    omega
  · refine ⟨by unfold t; omega, a, s', hsum', ?_⟩
    intro x hx j
    obtain ⟨hxΛ, hxA⟩ := mem_inter.mp hx
    by_cases hj : j = i
    · subst j
      simpa only [s', Function.update_self] using
        And.intro (hs x hxΛ i).1 (mem_filter.mp hxA).2
    · simpa [s', hj] using hs x hxΛ j
  · refine ⟨by unfold t; omega, Function.update a i (a i + t), s', hsum', ?_⟩
    intro x hx j
    obtain ⟨hxΛ, hxB⟩ := mem_inter.mp hx
    by_cases hj : j = i
    · subst j
      have hxlo : a i + t ≤ x i := (mem_filter.mp hxB).2
      have hxhi := (hs x hxΛ i).2
      simp only [s', Function.update_self]
      unfold t at *
      omega
    · simpa [s', hj] using hs x hxΛ j



/-- A power of the side sum absorbs the loss from both children of every split. -/
theorem power_cost (D : ℝ) (hD : 0 < D) :
    ∃ p : ℕ, ∀ m n : ℕ, 12 * m ≤ 11 * n → 2 * (m : ℝ) ^ p ≤ D * (n : ℝ) ^ p := by
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one (show 0 < D / 2 by positivity)
    (show (11 : ℝ) / 12 < 1 by norm_num)
  refine ⟨p, fun m n hmn => ?_⟩
  have hmn' : (12 : ℝ) * m ≤ 11 * n := by exact_mod_cast hmn
  calc
    _ ≤ 2 * ((11 / 12 : ℝ) * n) ^ p := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p)
        (by norm_num)
    _ = 2 * (11 / 12 : ℝ) ^ p * (n : ℝ) ^ p := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem cube_cost (L p : ℕ) (hL : 2 ≤ L) :
    ((↑(3 * L) : ℝ) ^ p) ≤ (L : ℝ) ^ ((↑(3 * p)) : ℝ) := by
  rw [Real.rpow_natCast, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
  push_cast
  calc
    (3 : ℝ) * L ≤ (L : ℝ) ^ 2 * L :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by ring

end

end CriticalGlauber
