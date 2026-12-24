-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Chebyshev

/-!
# The detectability lemma for a product of orthogonal projections

`P x`, `x ∈ ι`, are orthogonal projections, and two of them commute unless the indices are neighbours.  Each index has
at most six neighbours.  The product `W` of all `P x`, in any order, satisfies
`∑ x, ‖W f - P x (W f)‖ ^ 2 ≤ 36 (‖f‖ ^ 2 - ‖W f‖ ^ 2)`.  With a Poincaré inequality with constant `γ` this gives
`‖W f‖ ^ 2 ≤ (1 - d) ‖f‖ ^ 2`, `d = γ / (36 + γ)`, and with the Chebyshev bound a decay of correlations.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gu_pythagoras (P : Module.End ℝ E) (hsym : ∀ f g, inner ℝ (P f) g = inner ℝ f (P g))
    (hid : ∀ f, P (P f) = P f) (f : E) : ‖f‖ ^ 2 = ‖P f‖ ^ 2 + ‖f - P f‖ ^ 2 := by
  have h : inner ℝ (P f) (f - P f) = 0 := by rw [hsym, map_sub, hid, sub_self, inner_zero_right]
  have h2 := norm_add_sq_real (P f) (f - P f)
  rw [h, add_sub_cancel] at h2
  linarith

theorem gu_norm_le (P : Module.End ℝ E) (hsym : ∀ f g, inner ℝ (P f) g = inner ℝ f (P g))
    (hid : ∀ f, P (P f) = P f) (f : E) : ‖P f‖ ≤ ‖f‖ := by
  have h := gu_pythagoras P hsym hid f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖f - P f‖]) (norm_nonneg _)

theorem gu_norm_sub_le (P : Module.End ℝ E) (hsym : ∀ f g, inner ℝ (P f) g = inner ℝ f (P g))
    (hid : ∀ f, P (P f) = P f) (f : E) : ‖f - P f‖ ≤ ‖f‖ := by
  have h := gu_pythagoras P hsym hid f
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖P f‖]) (norm_nonneg _)

variable {ι : Type*} [DecidableEq ι] (P : ι → Module.End ℝ E)

omit [DecidableEq ι] in
theorem gu_inner_prod (hsym : ∀ x f g, inner ℝ (P x f) g = inner ℝ f (P x g)) (l : List ι) (f g : E) :
    inner ℝ ((l.map P).prod f) g = inner ℝ f ((l.reverse.map P).prod g) := by
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hsym, ih, List.reverse_cons, List.map_append,
      List.prod_append]
    simp

/-- The distances `e x` moved in the single steps control the distance of the result from the range of each `P x`. -/
theorem gu_run (hsym : ∀ x f g, inner ℝ (P x f) g = inner ℝ f (P x g)) (hid : ∀ x f, P x (P x f) = P x f)
    (adj : ι → ι → Prop) [DecidableRel adj] (hcomm : ∀ x y, ¬ adj x y → ∀ f, P x (P y f) = P y (P x f))
    (f : E) (l : List ι) (hl : l.Nodup) :
    ∃ e : ι → ℝ, (∀ y, 0 ≤ e y) ∧
      (∀ x ∈ l, ‖(l.map P).prod f - P x ((l.map P).prod f)‖ ≤ ∑ y ∈ l.toFinset with adj x y, e y) ∧
      ‖f‖ ^ 2 = ‖(l.map P).prod f‖ ^ 2 + ∑ y ∈ l.toFinset, e y ^ 2 := by
  induction l with
  | nil => exact ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩
  | cons z l ih =>
    obtain ⟨hz, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨e, he0, he1, he2⟩ := ih hl'
    set g := (l.map P).prod f with hg
    have hzl : z ∉ l.toFinset := by simpa using hz
    have hprod : ((z :: l).map P).prod f = P z g := by simp [hg]
    have hsame : ∀ s ⊆ l.toFinset, ∀ F : ℝ → ℝ,
        ∑ y ∈ s, F (Function.update e z ‖g - P z g‖ y) = ∑ y ∈ s, F (e y) := by
      intro s hs F
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hzl (hs hy))]
    refine ⟨Function.update e z ‖g - P z g‖, ?_, ?_, ?_⟩
    · intro y
      rcases eq_or_ne y z with rfl | hy
      · rw [Function.update_self]
        exact norm_nonneg _
      · rw [Function.update_of_ne hy]
        exact he0 y
    · intro x hx
      have hnn : ∀ s : Finset ι, 0 ≤ ∑ y ∈ s, Function.update e z ‖g - P z g‖ y := by
        intro s
        refine Finset.sum_nonneg fun y _ => ?_
        rcases eq_or_ne y z with rfl | hy
        · rw [Function.update_self]
          exact norm_nonneg _
        · rw [Function.update_of_ne hy]
          exact he0 y
      rw [hprod]
      rcases List.mem_cons.1 hx with rfl | hxl
      · rw [hid, sub_self, norm_zero]
        exact hnn _
      · have h1 := he1 x hxl
        have hs := hsame (l.toFinset.filter (adj x)) (Finset.filter_subset _ _) id
        simp only [id] at hs
        rw [List.toFinset_cons, Finset.filter_insert]
        by_cases hadj : adj x z
        · rw [ite_eq_left hadj, Finset.sum_insert (fun h => hzl (Finset.filter_subset _ _ h)), hs, Function.update_self]
          have h2 : P z g - P x (P z g) = (g - P x g) - ((g - P z g) - P x (g - P z g)) := by
            rw [map_sub]
            abel
          have h3 := gu_norm_sub_le (P x) (hsym x) (hid x) (g - P z g)
          rw [h2]
          exact (norm_sub_le _ _).trans (by linarith)
        · rw [ite_eq_right hadj, hs, hcomm x z hadj, ← map_sub]
          exact (gu_norm_le (P z) (hsym z) (hid z) _).trans h1
    · have hs := hsame l.toFinset subset_rfl fun t => t ^ 2
      rw [hprod, List.toFinset_cons, Finset.sum_insert hzl, hs, Function.update_self, he2,
        gu_pythagoras (P z) (hsym z) (hid z) g]
      ring

/-- The detectability lemma: `∑ x, ‖W f - P x (W f)‖ ^ 2 ≤ 36 (‖f‖ ^ 2 - ‖W f‖ ^ 2)`. -/
theorem gu_detect [Fintype ι] (hsym : ∀ x f g, inner ℝ (P x f) g = inner ℝ f (P x g))
    (hid : ∀ x f, P x (P x f) = P x f) (adj : ι → ι → Prop) [DecidableRel adj] (hadj : ∀ x y, adj x y → adj y x)
    (hcomm : ∀ x y, ¬ adj x y → ∀ f, P x (P y f) = P y (P x f))
    (hdeg : ∀ x, (univ.filter (adj x)).card ≤ 6) (l : List ι) (hl : l.Nodup) (hall : ∀ x, x ∈ l) (f : E) :
    ∑ x, ‖(l.map P).prod f - P x ((l.map P).prod f)‖ ^ 2 ≤ 36 * (‖f‖ ^ 2 - ‖(l.map P).prod f‖ ^ 2) := by
  obtain ⟨e, he0, he1, he2⟩ := gu_run P hsym hid adj hcomm f l hl
  have huniv : l.toFinset = univ := by
    ext x
    simp [hall x]
  rw [huniv] at he1 he2
  have hdeg' : ∀ x, ((univ.filter (adj x)).card : ℝ) ≤ 6 := fun x => by exact_mod_cast hdeg x
  have h1 : ∀ x, ‖(l.map P).prod f - P x ((l.map P).prod f)‖ ^ 2 ≤ 6 * ∑ y with adj x y, e y ^ 2 := by
    intro x
    calc ‖(l.map P).prod f - P x ((l.map P).prod f)‖ ^ 2 ≤ (∑ y with adj x y, e y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (he1 x (hall x)) 2
      _ ≤ (univ.filter (adj x)).card * ∑ y with adj x y, e y ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 6 * ∑ y with adj x y, e y ^ 2 :=
          mul_le_mul_of_nonneg_right (hdeg' x) (Finset.sum_nonneg fun y _ => sq_nonneg _)
  have h2 : ∑ x, ∑ y with adj x y, e y ^ 2 ≤ 6 * ∑ y, e y ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans ?_ (hdeg' y)
    exact_mod_cast Finset.card_le_card fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hadj x y hx
  calc ∑ x, ‖(l.map P).prod f - P x ((l.map P).prod f)‖ ^ 2 ≤ ∑ x, 6 * ∑ y with adj x y, e y ^ 2 :=
        Finset.sum_le_sum fun x _ => h1 x
    _ = 6 * ∑ x, ∑ y with adj x y, e y ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 6 * (6 * ∑ y, e y ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 36 * (‖f‖ ^ 2 - ‖(l.map P).prod f‖ ^ 2) := by rw [he2]; ring

/-- Decay of correlations for vectors that do not feel `k` rounds of the projections. -/
theorem gu_abstract [FiniteDimensional ℝ E] [Fintype ι] (hsym : ∀ x f g, inner ℝ (P x f) g = inner ℝ f (P x g))
    (hid : ∀ x f, P x (P x f) = P x f) (adj : ι → ι → Prop) [DecidableRel adj] (hadj : ∀ x y, adj x y → adj y x)
    (hcomm : ∀ x y, ¬ adj x y → ∀ f, P x (P y f) = P y (P x f))
    (hdeg : ∀ x, (univ.filter (adj x)).card ≤ 6) (l : List ι) (hl : l.Nodup) (hall : ∀ x, x ∈ l)
    (one : E) (hone : ∀ x, P x one = one) {γ : ℝ} (hγ : 0 ≤ γ)
    (hgap : ∀ f, inner ℝ one f = 0 → γ * ‖f‖ ^ 2 ≤ ∑ x, ‖f - P x f‖ ^ 2) {U V : E} (hU : inner ℝ one U = 0)
    (hV : inner ℝ one V = 0) (k : ℕ)
    (hinv : ∀ j ≤ k, inner ℝ U ((((l.reverse.map P).prod * (l.map P).prod) ^ j) V) = inner ℝ U V) :
    |inner ℝ U V| ≤ 2 * Real.exp (-(2 * k * √(γ / (36 + γ)))) * (‖U‖ * ‖V‖) := by
  have hfix : ∀ m : List ι, (m.map P).prod one = one := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, hone]
  have hmean : ∀ (m : List ι) (f : E), inner ℝ one f = 0 → inner ℝ one ((m.map P).prod f) = 0 := by
    intro m f hf
    have h := gu_inner_prod P hsym m.reverse one f
    rw [List.reverse_reverse, hfix] at h
    rw [← h, hf]
  set W := (l.map P).prod with hW
  set W' := (l.reverse.map P).prod with hW'
  have hWW : ∀ f g, inner ℝ (W f) g = inner ℝ f (W' g) := gu_inner_prod P hsym l
  have hcontr : ∀ f, inner ℝ one f = 0 → ‖W f‖ ^ 2 ≤ (1 - γ / (36 + γ)) * ‖f‖ ^ 2 := by
    intro f hf
    have h1 := gu_detect P hsym hid adj hadj hcomm hdeg l hl hall f
    have h2 := hgap (W f) (hmean l f hf)
    have h3 : 1 - γ / (36 + γ) = 36 / (36 + γ) := by
      field_simp
      ring
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    rw [← hW] at h1
    linarith
  set F : Submodule ℝ E := LinearMap.ker (innerₛₗ ℝ one) with hF
  have hmem : ∀ f, f ∈ F ↔ inner ℝ one f = 0 := fun f => by simp [hF]
  have hQF : ∀ f ∈ F, (W' * W) f ∈ F := by
    intro f hf
    rw [hmem] at hf ⊢
    exact hmean _ _ (hmean _ _ hf)
  have key := gu_cheb_bound ((W' * W).restrict hQF) (d := γ / (36 + γ)) ?_ (by positivity) ?_ ?_ ?_
    ⟨U, (hmem U).2 hU⟩ ⟨V, (hmem V).2 hV⟩ k ?_
  · simpa using key
  · intro f g
    simp only [Submodule.coe_inner, LinearMap.coe_restrict_apply, Module.End.mul_apply]
    rw [← hWW, real_inner_comm, ← hWW, real_inner_comm]
  · rw [div_lt_one (by linarith)]
    linarith
  · intro f
    simp only [Submodule.coe_inner, LinearMap.coe_restrict_apply, Module.End.mul_apply]
    rw [← hWW]
    exact real_inner_self_nonneg
  · intro f
    simp only [Submodule.coe_inner, LinearMap.coe_restrict_apply, Module.End.mul_apply]
    rw [← hWW, real_inner_self_eq_norm_sq]
    exact hcontr f ((hmem f).1 f.2)
  · intro j hj
    rw [Module.End.pow_restrict, Submodule.coe_inner, Submodule.coe_inner, LinearMap.coe_restrict_apply]
    exact hinv j hj

end CriticalGlauber
