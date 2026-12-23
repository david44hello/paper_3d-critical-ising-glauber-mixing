-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# A polynomial-in-`L` time scale dominates the volume terms

A set `Λ` in a box of side `L` has at most `L³` sites. Hence the expression
`2 (n (n + 64) + n L^c ((2K + n + 64) n + 512) + 16)`, with `n = |Λ|`, is at most `n t` as soon
as `t ≥ L^C`, for a single exponent `C` depending only on `K` and `c`.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

/-- A set in a box of side `L` has at most `L³` sites. -/
theorem h8_card_le_cube {Λ : Finset Site} {a : Site} {L : ℕ} (hΛ : InBox Λ a L) :
    Λ.card ≤ L ^ 3 := by
  have hsub : Λ ⊆ Fintype.piFinset fun i : Fin 3 => Finset.Ico (a i) (a i + L) := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    exact hΛ x hx i
  calc Λ.card ≤ (Fintype.piFinset fun i : Fin 3 => Finset.Ico (a i) (a i + L)).card :=
        Finset.card_le_card hsub
    _ = L ^ 3 := by
        rw [Fintype.card_piFinset]
        simp [Int.card_Ico]

/-- The real-valued form: `1 ≤ n ≤ L³` for a nonempty set in a box of side `L`. -/
theorem h8_card_bounds {Λ : Finset Site} {a : Site} {L : ℕ} (hΛ : InBox Λ a L)
    (hne : Λ.Nonempty) : 1 ≤ (Λ.card : ℝ) ∧ (Λ.card : ℝ) ≤ (L : ℝ) ^ 3 := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hne.card_pos
  · exact_mod_cast h8_card_le_cube hΛ

/-- If `1 ≤ n ≤ M`, `1 ≤ M`, `P ≤ Q` and `1 ≤ Q`, the volume expression is at most
`n (4K + 1316) Q M²`. -/
theorem h8_poly_bound (K n M P : ℝ) (hK : 0 ≤ K) (hn1 : 1 ≤ n) (hnM : n ≤ M) (hM : 1 ≤ M)
    (Q : ℝ) (hPQ : P ≤ Q) (hQ : 1 ≤ Q) :
    2 * (n * (n + 64) + n * P * ((2 * K + n + 64) * n + 512) + 16) ≤
      n * ((4 * K + 1316) * Q * M ^ 2) := by
  have hn0 : 0 ≤ n := by linarith
  have h1 : n + 64 + 16 ≤ 81 * M ^ 2 := by nlinarith
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hnn : n * n ≤ M ^ 2 := by nlinarith
  have hKn : K * n ≤ K * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hK
  have h2 : (2 * K + n + 64) * n + 512 ≤ (2 * K + 577) * M ^ 2 := by nlinarith
  have h2' : 0 ≤ (2 * K + n + 64) * n + 512 := by positivity
  have h3 : P * ((2 * K + n + 64) * n + 512) ≤ Q * ((2 * K + 577) * M ^ 2) := by
    calc P * ((2 * K + n + 64) * n + 512) ≤ Q * ((2 * K + n + 64) * n + 512) :=
          mul_le_mul_of_nonneg_right hPQ h2'
      _ ≤ Q * ((2 * K + 577) * M ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 81 * M ^ 2 ≤ Q * (81 * M ^ 2) := by
    have : 0 ≤ 81 * M ^ 2 := by positivity
    nlinarith
  have h16 : 16 ≤ n * 16 := by linarith
  have key : 2 * (n * (n + 64) + n * P * ((2 * K + n + 64) * n + 512) + 16) ≤
      n * (2 * ((n + 64 + 16) + P * ((2 * K + n + 64) * n + 512))) := by nlinarith
  calc _ ≤ n * (2 * ((n + 64 + 16) + P * ((2 * K + n + 64) * n + 512))) := key
    _ ≤ n * (2 * (Q * (81 * M ^ 2) + Q * ((2 * K + 577) * M ^ 2))) := by
        gcongr
        linarith
    _ = n * ((4 * K + 1316) * Q * M ^ 2) := by ring

theorem h8_scale_proof (K c : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
      ∀ t : ℝ, (L : ℝ) ^ C ≤ t →
        let n := (Λ.card : ℝ)
        2 * (n * (n + 64) + n * (L : ℝ) ^ c * ((2 * K + n + 64) * n + 512) + 16) ≤ n * t := by
  set N : ℕ := ⌈4 * K + 1316⌉₊ with hNdef
  refine ⟨max c 0 + ((6 + N : ℕ) : ℝ), ?_⟩
  intro L hL a Λ hΛ hne t ht n
  obtain ⟨hn1, hnM⟩ := h8_card_bounds hΛ hne
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hM : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hPQ : (L : ℝ) ^ c ≤ (L : ℝ) ^ max c 0 :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left c 0)
  have hQ : (1 : ℝ) ≤ (L : ℝ) ^ max c 0 := Real.one_le_rpow hL1 (le_max_right c 0)
  have hbound := h8_poly_bound K n ((L : ℝ) ^ 3) ((L : ℝ) ^ c) hK hn1 hnM hM
    ((L : ℝ) ^ max c 0) hPQ hQ
  -- `L^C = L^e · L⁶ · L^N` and `L^N ≥ 2^N ≥ N ≥ 4K + 1316`.
  have hsplit : (L : ℝ) ^ (max c 0 + ((6 + N : ℕ) : ℝ)) =
      (L : ℝ) ^ max c 0 * ((L : ℝ) ^ 3) ^ 2 * (L : ℝ) ^ N := by
    rw [Real.rpow_add hL0, Real.rpow_natCast, pow_add, ← pow_mul]
    ring
  have hN : 4 * K + 1316 ≤ (L : ℝ) ^ N := by
    have h1 : 4 * K + 1316 ≤ (N : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : (2 : ℝ) ^ N ≤ (L : ℝ) ^ N := pow_le_pow_left₀ (by norm_num) hL2 N
    linarith
  have hfinal : (4 * K + 1316) * (L : ℝ) ^ max c 0 * ((L : ℝ) ^ 3) ^ 2 ≤ t := by
    rw [hsplit] at ht
    have hpos : 0 ≤ (L : ℝ) ^ max c 0 * ((L : ℝ) ^ 3) ^ 2 := by positivity
    nlinarith
  have hn0 : 0 ≤ n := by linarith
  calc _ ≤ n * ((4 * K + 1316) * (L : ℝ) ^ max c 0 * ((L : ℝ) ^ 3) ^ 2) := hbound
    _ ≤ n * t := mul_le_mul_of_nonneg_left hfinal hn0

end CriticalGlauber
