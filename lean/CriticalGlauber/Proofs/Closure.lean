-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Conditioning an Ising measure on the spins outside a set

Fix a finite set `Λ`, a set `A`, and a configuration `σ` of `Λ`. Conditioning the Ising measure
`isingMeasure Λ J h η` on the spins of `σ` at the sites of `Λ` outside `A` gives the Ising
measure on `Λ ∩ A` with boundary condition `extend σ η`.

* `h4_restrict A τ` restricts a configuration of `Λ` to `Λ ∩ A`, and `h4_glue A σ ρ` is the
  configuration equal to `ρ` on `Λ ∩ A` and to `σ` elsewhere in `Λ`. They are inverse
  bijections between the fiber `fiber A σ` and the configurations of `Λ ∩ A`.
* `h4_closure`: the conditional law at a configuration `τ` of the fiber is the Ising measure on
  `Λ ∩ A` at the restriction of `τ`.
* `h4_expect_cond`, `h4_variance_cond`: means and variances under the conditional law are means
  and variances under the Ising measure on `Λ ∩ A` of the glued function.
* `h4_condVar_cond`: the single-site conditional variances agree at every site of `A`.
* `h4_jointProb_cond`, `h4_marginalProb_cond`: probabilities of events on sites of `A` agree.
* Basics: `h4_isingWeight_pos`, `h4_isingMeasure_pos`, `h4_isingMeasure_sum`.

The proof: the Ising energy of `h4_glue A σ ρ` on `Λ` is the Ising energy of `ρ` on `Λ ∩ A`
(boundary condition `extend σ η`) plus a constant that does not depend on `ρ`, so the two
measures are proportional on the fiber.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

/-! ### Basic facts on the Ising weights -/

theorem h4_isingWeight_pos {Λ : Finset Site} (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : 0 < isingWeight Λ J h η σ :=
  Real.exp_pos _

theorem h4_partition_pos (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool) :
    0 < ∑ τ : Config Λ, isingWeight Λ J h η τ :=
  Finset.sum_pos (fun τ _ => h4_isingWeight_pos J h η τ) Finset.univ_nonempty

theorem h4_isingMeasure_pos {Λ : Finset Site} (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : 0 < isingMeasure Λ J h η σ :=
  div_pos (h4_isingWeight_pos J h η σ) (h4_partition_pos Λ J h η)

theorem h4_isingMeasure_sum (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool) :
    ∑ σ : Config Λ, isingMeasure Λ J h η σ = 1 := by
  unfold isingMeasure
  rw [← Finset.sum_div, div_self (h4_partition_pos Λ J h η).ne']

/-! ### Restriction and gluing -/

variable {Λ : Finset Site} (A : Finset Site)

/-- restriction of a configuration of Λ to Λ ∩ A -/
def h4_restrict (τ : Config Λ) : Config (Λ ∩ A) := fun x => τ ⟨x.1, (Finset.mem_inter.1 x.2).1⟩

/-- the configuration equal to ρ on Λ ∩ A and to σ elsewhere in Λ -/
def h4_glue (σ : Config Λ) (ρ : Config (Λ ∩ A)) : Config Λ :=
  fun x => if hx : (x : Site) ∈ A then ρ ⟨x.1, Finset.mem_inter.2 ⟨x.2, hx⟩⟩ else σ x

theorem h4_mem_fiber_iff {S : Finset Site} (B : Finset Site) (σ τ : Config S) :
    τ ∈ fiber B σ ↔ ∀ x : S, (x : Site) ∉ B → τ x = σ x := by
  simp [fiber]

theorem h4_glue_mem_fiber (σ : Config Λ) (ρ : Config (Λ ∩ A)) : h4_glue A σ ρ ∈ fiber A σ := by
  rw [h4_mem_fiber_iff]
  intro x hx
  simp [h4_glue, hx]

theorem h4_restrict_glue (σ : Config Λ) (ρ : Config (Λ ∩ A)) :
    h4_restrict A (h4_glue A σ ρ) = ρ := by
  funext x
  have hxA : (x : Site) ∈ A := (Finset.mem_inter.1 x.2).2
  simp [h4_restrict, h4_glue, hxA]

theorem h4_glue_restrict (σ τ : Config Λ) (hτ : τ ∈ fiber A σ) :
    h4_glue A σ (h4_restrict A τ) = τ := by
  rw [h4_mem_fiber_iff] at hτ
  funext x
  by_cases hx : (x : Site) ∈ A
  · simp [h4_glue, h4_restrict, hx]
  · simp [h4_glue, hx, hτ x hx]

/-- Gluing commutes with the fibers of any set: `h4_glue A σ ρ'` agrees with `h4_glue A σ ρ`
off `B` exactly when `ρ'` agrees with `ρ` off `B`. -/
theorem h4_glue_mem_fiber_glue (σ : Config Λ) (ρ ρ' : Config (Λ ∩ A)) (B : Finset Site) :
    h4_glue A σ ρ' ∈ fiber B (h4_glue A σ ρ) ↔ ρ' ∈ fiber B ρ := by
  rw [h4_mem_fiber_iff, h4_mem_fiber_iff]
  constructor
  · intro hh y hy
    have hyA : (y : Site) ∈ A := (Finset.mem_inter.1 y.2).2
    have := hh ⟨y.1, (Finset.mem_inter.1 y.2).1⟩ hy
    simpa [h4_glue, hyA] using this
  · intro hh y hy
    by_cases hyA : (y : Site) ∈ A
    · simpa [h4_glue, hyA] using hh ⟨y.1, Finset.mem_inter.2 ⟨y.2, hyA⟩⟩ hy
    · simp [h4_glue, hyA]

theorem h4_fiber_glue_subset (σ : Config Λ) (ρ : Config (Λ ∩ A)) (B : Finset Site)
    (hB : B ⊆ A) : fiber B (h4_glue A σ ρ) ⊆ fiber A σ := by
  intro τ hτ
  rw [h4_mem_fiber_iff] at hτ ⊢
  intro y hy
  rw [hτ y (fun hyB => hy (hB hyB))]
  simp [h4_glue, hy]

/-- An event on the sites of `B ⊆ A` holds for `h4_glue A σ ρ` exactly when it holds for `ρ`. -/
theorem h4_glue_agree (σ : Config Λ) (ρ : Config (Λ ∩ A)) (B : Finset Site) (hB : B ⊆ A)
    (b : Site → Bool) :
    (∀ x : Λ, (x : Site) ∈ B → h4_glue A σ ρ x = b x) ↔
      (∀ x : (Λ ∩ A : Finset Site), (x : Site) ∈ B → ρ x = b x) := by
  constructor
  · intro hh y hy
    have hyA : (y : Site) ∈ A := (Finset.mem_inter.1 y.2).2
    simpa [h4_glue, hyA] using hh ⟨y.1, (Finset.mem_inter.1 y.2).1⟩ hy
  · intro hh y hy
    have hyA : (y : Site) ∈ A := hB hy
    simpa [h4_glue, hyA] using hh ⟨y.1, Finset.mem_inter.2 ⟨y.2, hyA⟩⟩ hy

/-- A sum over the configurations of `Λ` of a function vanishing off the fiber `fiber A σ` is a
sum over the configurations of `Λ ∩ A`. -/
theorem h4_sum_fiber (σ : Config Λ) (F : Config Λ → ℝ) (hF : ∀ τ, τ ∉ fiber A σ → F τ = 0) :
    ∑ τ, F τ = ∑ ρ, F (h4_glue A σ ρ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (fiber A σ)) (fun τ _ hτ => hF τ hτ)]
  exact Finset.sum_nbij' (h4_restrict A) (h4_glue A σ) (fun _ _ => Finset.mem_univ _)
    (fun ρ _ => h4_glue_mem_fiber A σ ρ) (fun τ hτ => h4_glue_restrict A σ τ hτ)
    (fun ρ _ => h4_restrict_glue A σ ρ) (fun τ hτ => by rw [h4_glue_restrict A σ τ hτ])

/-- A sum over a set of configurations inside the fiber `fiber A σ`, as a sum over the
configurations of `Λ ∩ A`. -/
theorem h4_sum_sub (σ : Config Λ) (S : Finset (Config Λ)) (hS : S ⊆ fiber A σ)
    (F : Config Λ → ℝ) :
    ∑ τ ∈ S, F τ = ∑ ρ, if h4_glue A σ ρ ∈ S then F (h4_glue A σ ρ) else 0 := by
  have h1 := h4_sum_fiber A σ (fun τ => if τ ∈ S then F τ else 0)
    (fun τ hτ => ite_eq_right (fun hτS => hτ (hS hτS)))
  rw [← h1, Finset.sum_ite_mem, Finset.univ_inter]

/-! ### The energy of a glued configuration -/

theorem h4_extend_outside {S : Finset Site} (ρ : Config S) (G : Site → Bool) {y : Site}
    (hy : y ∉ S) : extend ρ G y = G y := by
  simp [extend, hy]

theorem h4_extend_glue (σ : Config Λ) (ρ : Config (Λ ∩ A)) (η : Site → Bool) :
    extend (h4_glue A σ ρ) η = extend ρ (extend σ η) := by
  funext y
  by_cases hyΛ : y ∈ Λ
  · by_cases hyA : y ∈ A
    · have hyΛA : y ∈ Λ ∩ A := Finset.mem_inter.2 ⟨hyΛ, hyA⟩
      simp [extend, h4_glue, hyΛ, hyA, hyΛA]
    · have hyΛA : y ∉ Λ ∩ A := fun hh => hyA (Finset.mem_inter.1 hh).2
      simp [extend, h4_glue, hyΛ, hyA, hyΛA]
  · have hyΛA : y ∉ Λ ∩ A := fun hh => hyΛ (Finset.mem_inter.1 hh).1
    simp [extend, hyΛ, hyΛA]

theorem h4_edgeBases_subset (i : Fin 3) : edgeBases (Λ ∩ A) i ⊆ edgeBases Λ i := by
  intro x hx
  simp only [edgeBases, Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with hx | ⟨y, hy, rfl⟩
  · exact Or.inl (Finset.mem_inter.1 hx).1
  · exact Or.inr ⟨y, (Finset.mem_inter.1 hy).1, rfl⟩

theorem h4_not_mem_edgeBases {S : Finset Site} {i : Fin 3} {x : Site}
    (hx : x ∉ edgeBases S i) : x ∉ S ∧ x + unitVec i ∉ S := by
  simp only [edgeBases, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hx
  exact ⟨hx.1, fun hmem => hx.2 _ hmem (by simp)⟩

/-- The energy of the edges and fields of `Λ` not seen by `Λ ∩ A`; it depends only on `σ`. -/
noncomputable def h4_energyGap (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    ℝ :=
  (∑ i : Fin 3, ∑ x ∈ edgeBases Λ i \ edgeBases (Λ ∩ A) i,
      J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))) +
    ∑ x ∈ Λ \ (Λ ∩ A), h x * spin (extend σ η x)

theorem h4_energy_glue (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (ρ : Config (Λ ∩ A)) :
    isingEnergy Λ J h η (h4_glue A σ ρ) =
      isingEnergy (Λ ∩ A) J h (extend σ η) ρ + h4_energyGap A J h η σ := by
  unfold isingEnergy h4_energyGap
  rw [h4_extend_glue]
  have hedge : ∀ i : Fin 3,
      ∑ x ∈ edgeBases Λ i, J x i * spin (extend ρ (extend σ η) x) *
          spin (extend ρ (extend σ η) (x + unitVec i)) =
        ∑ x ∈ edgeBases Λ i \ edgeBases (Λ ∩ A) i,
            J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i)) +
          ∑ x ∈ edgeBases (Λ ∩ A) i, J x i * spin (extend ρ (extend σ η) x) *
            spin (extend ρ (extend σ η) (x + unitVec i)) := by
    intro i
    rw [← Finset.sum_sdiff (h4_edgeBases_subset A i)]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨h1, h2⟩ := h4_not_mem_edgeBases (Finset.mem_sdiff.1 hx).2
    rw [h4_extend_outside ρ _ h1, h4_extend_outside ρ _ h2]
  have hfield : ∑ x ∈ Λ, h x * spin (extend ρ (extend σ η) x) =
      ∑ x ∈ Λ \ (Λ ∩ A), h x * spin (extend σ η x) +
        ∑ x ∈ Λ ∩ A, h x * spin (extend ρ (extend σ η) x) := by
    rw [← Finset.sum_sdiff Finset.inter_subset_left]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [h4_extend_outside ρ _ (Finset.mem_sdiff.1 hx).2]
  rw [Finset.sum_congr rfl (fun i _ => hedge i), Finset.sum_add_distrib, hfield]
  ring

/-- On the fiber, the Ising measure on `Λ` is a fixed positive multiple of the Ising measure on
`Λ ∩ A` with boundary condition `extend σ η`. -/
theorem h4_isingMeasure_glue (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : Config (Λ ∩ A),
      isingMeasure Λ J h η (h4_glue A σ ρ) = c * isingMeasure (Λ ∩ A) J h (extend σ η) ρ := by
  have hZ := h4_partition_pos Λ J h η
  have hZ' := h4_partition_pos (Λ ∩ A) J h (extend σ η)
  refine ⟨Real.exp (h4_energyGap A J h η σ) * (∑ τ : Config (Λ ∩ A),
      isingWeight (Λ ∩ A) J h (extend σ η) τ) / ∑ τ : Config Λ, isingWeight Λ J h η τ,
    by positivity, fun ρ => ?_⟩
  unfold isingMeasure
  rw [isingWeight, h4_energy_glue, Real.exp_add, ← isingWeight]
  field_simp

/-! ### The conditional law -/

theorem h4_condMeasure_glue (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (ρ : Config (Λ ∩ A)) :
    condMeasure (isingMeasure Λ J h η) A σ (h4_glue A σ ρ) =
      isingMeasure (Λ ∩ A) J h (extend σ η) ρ := by
  obtain ⟨c, hc, hμ⟩ := h4_isingMeasure_glue A J h η σ
  have hsum : ∑ τ ∈ fiber A σ, isingMeasure Λ J h η τ = c := by
    rw [h4_sum_sub A σ (fiber A σ) subset_rfl]
    simp only [h4_glue_mem_fiber, ite_true, hμ]
    rw [← Finset.mul_sum, h4_isingMeasure_sum, mul_one]
  unfold condMeasure
  rw [ite_eq_left (h4_glue_mem_fiber A σ ρ), hsum, hμ]
  field_simp

/-- **Closure under conditioning.** The conditional law of an Ising measure on `Λ`, given the
spins of `σ` at the sites of `Λ` outside `A`, is the Ising measure on `Λ ∩ A` with boundary
condition `extend σ η`. -/
theorem h4_closure (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ τ : Config Λ)
    (hτ : τ ∈ fiber A σ) :
    condMeasure (isingMeasure Λ J h η) A σ τ =
      isingMeasure (Λ ∩ A) J h (extend σ η) (h4_restrict A τ) := by
  conv_lhs => rw [← h4_glue_restrict A σ τ hτ]
  exact h4_condMeasure_glue A J h η σ _

theorem h4_condMeasure_zero (μ : Config Λ → ℝ) (B : Finset Site) (σ τ : Config Λ)
    (hτ : τ ∉ fiber B σ) : condMeasure μ B σ τ = 0 := by
  simp [condMeasure, hτ]

/-- Transfer of means along gluing. -/
theorem h4_expect_transfer (σ : Config Λ) (ν : Config Λ → ℝ) (ν' : Config (Λ ∩ A) → ℝ)
    (h0 : ∀ τ, τ ∉ fiber A σ → ν τ = 0) (h1 : ∀ ρ, ν (h4_glue A σ ρ) = ν' ρ)
    (g : Config Λ → ℝ) : expect ν g = expect ν' (fun ρ => g (h4_glue A σ ρ)) := by
  unfold expect
  rw [h4_sum_fiber A σ (fun τ => ν τ * g τ) (fun τ hτ => by simp [h0 τ hτ])]
  simp only [h1]

/-- Transfer of variances along gluing. -/
theorem h4_variance_transfer (σ : Config Λ) (ν : Config Λ → ℝ) (ν' : Config (Λ ∩ A) → ℝ)
    (h0 : ∀ τ, τ ∉ fiber A σ → ν τ = 0) (h1 : ∀ ρ, ν (h4_glue A σ ρ) = ν' ρ)
    (g : Config Λ → ℝ) : variance ν g = variance ν' (fun ρ => g (h4_glue A σ ρ)) := by
  unfold variance
  rw [h4_expect_transfer A σ ν ν' h0 h1 g]
  exact h4_expect_transfer A σ ν ν' h0 h1 _

theorem h4_expect_cond (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (f : Config Λ → ℝ) :
    expect (condMeasure (isingMeasure Λ J h η) A σ) f =
      expect (isingMeasure (Λ ∩ A) J h (extend σ η)) (fun ρ => f (h4_glue A σ ρ)) :=
  h4_expect_transfer A σ _ _ (h4_condMeasure_zero _ A σ) (h4_condMeasure_glue A J h η σ) f

theorem h4_variance_cond (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (f : Config Λ → ℝ) :
    variance (condMeasure (isingMeasure Λ J h η) A σ) f =
      variance (isingMeasure (Λ ∩ A) J h (extend σ η)) (fun ρ => f (h4_glue A σ ρ)) :=
  h4_variance_transfer A σ _ _ (h4_condMeasure_zero _ A σ) (h4_condMeasure_glue A J h η σ) f

/-- For `B ⊆ A`, conditioning the Ising measure on `Λ` at a glued configuration off `B` is
conditioning the Ising measure on `Λ ∩ A` off `B`. -/
theorem h4_condMeasure_glue_sub (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) (B : Finset Site) (hB : B ⊆ A) (ρ ρ' : Config (Λ ∩ A)) :
    condMeasure (isingMeasure Λ J h η) B (h4_glue A σ ρ) (h4_glue A σ ρ') =
      condMeasure (isingMeasure (Λ ∩ A) J h (extend σ η)) B ρ ρ' := by
  obtain ⟨c, hc, hμ⟩ := h4_isingMeasure_glue A J h η σ
  unfold condMeasure
  rw [h4_sum_sub A σ _ (h4_fiber_glue_subset A σ ρ B hB)]
  simp only [h4_glue_mem_fiber_glue, hμ]
  split_ifs with hmem
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'
  · rfl

theorem h4_condVar_cond (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (f : Config Λ → ℝ) (x : Site) (hx : x ∈ A) (ρ : Config (Λ ∩ A)) :
    condVar (isingMeasure (Λ ∩ A) J h (extend σ η)) {x} (fun ρ' => f (h4_glue A σ ρ')) ρ =
      condVar (isingMeasure Λ J h η) {x} f (h4_glue A σ ρ) := by
  have hsub : ({x} : Finset Site) ⊆ A := Finset.singleton_subset_iff.2 hx
  unfold condVar
  refine (h4_variance_transfer A σ _ _ (fun τ hτ => ?_)
    (h4_condMeasure_glue_sub A J h η σ {x} hsub ρ) f).symm
  exact h4_condMeasure_zero _ _ _ _ (fun hmem => hτ (h4_fiber_glue_subset A σ ρ _ hsub hmem))

theorem h4_jointProb_cond (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (B D : Finset Site) (hB : B ⊆ A) (hD : D ⊆ A) (b e : Site → Bool) :
    jointProb (condMeasure (isingMeasure Λ J h η) A σ) B D b e =
      jointProb (isingMeasure (Λ ∩ A) J h (extend σ η)) B D b e := by
  unfold jointProb
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (h4_sum_fiber A σ _ (fun τ hτ => ?_)).trans (Finset.sum_congr rfl fun ρ _ => ?_)
  · simp [h4_condMeasure_zero _ A σ τ hτ]
  · simp only [h4_condMeasure_glue, h4_glue_agree A σ ρ B hB, h4_glue_agree A σ ρ D hD]

theorem h4_marginalProb_cond (J : Couplings) (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ)
    (B : Finset Site) (hB : B ⊆ A) (b : Site → Bool) :
    marginalProb (condMeasure (isingMeasure Λ J h η) A σ) B b =
      marginalProb (isingMeasure (Λ ∩ A) J h (extend σ η)) B b := by
  unfold marginalProb
  rw [Finset.sum_filter, Finset.sum_filter]
  refine (h4_sum_fiber A σ _ (fun τ hτ => ?_)).trans (Finset.sum_congr rfl fun ρ _ => ?_)
  · simp [h4_condMeasure_zero _ A σ τ hτ]
  · simp only [h4_condMeasure_glue, h4_glue_agree A σ ρ B hB]

end CriticalGlauber
