-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Proofs.BlockComparison
public import CriticalGlauber.Proofs.Rare

/-!
# Masses of cylinders and decoupling of two sets given a third

`mass μ S σ` is the probability that the spins in `S` agree with `σ`.  `Dec μ O P W K` says that, given the spins in `O`, the
probabilities of assignments of `P` and of `W` are independent up to the factor `exp K`.  There are two rules: the chain rule
`Dec.chain`, and `dec_of_average`, for a set `P` inside a region `I` such that the law of `P` given all spins outside `I` changes at most
by the factor `exp K` when the spins outside `I` and outside `O` change.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

/-- The configurations that agree with `σ` on `S`. -/
def agree (S : Finset Site) (σ : Config Λ) : Finset (Config Λ) :=
  univ.filter fun τ => ∀ x : Λ, (x : Site) ∈ S → τ x = σ x

theorem mem_agree {S : Finset Site} {σ τ : Config Λ} : τ ∈ agree S σ ↔ ∀ x : Λ, (x : Site) ∈ S → τ x = σ x := by
  simp [agree]

theorem self_mem_agree (S : Finset Site) (σ : Config Λ) : σ ∈ agree S σ := mem_agree.mpr fun _ _ => rfl

theorem agree_congr {S : Finset Site} {σ τ : Config Λ} (h : τ ∈ agree S σ) : agree S τ = agree S σ := by
  ext ρ
  rw [mem_agree, mem_agree]
  exact forall₂_congr fun x hx => by rw [mem_agree.mp h x hx]

theorem agree_union (S T : Finset Site) (σ τ : Config Λ) : τ ∈ agree (S ∪ T) σ ↔ τ ∈ agree S σ ∧ τ ∈ agree T σ := by
  simp only [mem_agree, mem_union]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩, fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem mem_fiber_iff_agree (A : Finset Site) (σ τ : Config Λ) : τ ∈ fiber A σ ↔ τ ∈ agree (Λ \ A) σ := by
  rw [h4_mem_fiber_iff, mem_agree]
  exact forall_congr' fun x => by simp [x.property]

/-- The probability that the spins in `S` agree with `σ`. -/
def mass (μ : Config Λ → ℝ) (S : Finset Site) (σ : Config Λ) : ℝ := ∑ τ ∈ agree S σ, μ τ

theorem mass_eq_cylinder (μ : Config Λ → ℝ) (S : Finset Site) (σ : Config Λ) : mass μ S σ = cylinder μ S σ :=
  (cylinder_eq μ S σ).symm

theorem mass_pos (hμ : ∀ σ, 0 < μ σ) (S : Finset Site) (σ : Config Λ) : 0 < mass μ S σ :=
  sum_pos (fun τ _ => hμ τ) ⟨σ, self_mem_agree S σ⟩

theorem mass_congr {S : Finset Site} {σ τ : Config Λ} (h : τ ∈ agree S σ) : mass μ S τ = mass μ S σ := by
  rw [mass, mass, agree_congr h]

theorem mass_empty (hμ1 : ∑ σ, μ σ = 1) (σ : Config Λ) : mass μ ∅ σ = 1 := by
  rw [mass, ← hμ1]
  congr 1
  ext τ
  simp [mem_agree]

/-- Given the spins in `O`, the assignments of `P` and `W` are independent up to the factor `exp K`. -/
def Dec (μ : Config Λ → ℝ) (O P W : Finset Site) (K : ℝ) : Prop :=
  ∀ σ : Config Λ,
    Real.exp (-K) * (mass μ (O ∪ P) σ * mass μ (O ∪ W) σ) ≤ mass μ (O ∪ P ∪ W) σ * mass μ O σ ∧
      mass μ (O ∪ P ∪ W) σ * mass μ O σ ≤ Real.exp K * (mass μ (O ∪ P) σ * mass μ (O ∪ W) σ)

theorem Dec.mono (hμ : ∀ σ, 0 < μ σ) {O P W : Finset Site} {K K' : ℝ} (h : Dec μ O P W K) (hK : K ≤ K') :
    Dec μ O P W K' := fun σ => by
  have hp := (mul_pos (mass_pos hμ (O ∪ P) σ) (mass_pos hμ (O ∪ W) σ)).le
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hK)) hp).trans (h σ).1,
    (h σ).2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hK) hp)⟩

theorem dec_empty (O W : Finset Site) : Dec μ O ∅ W 0 := fun σ => by
  rw [union_empty, neg_zero, Real.exp_zero, one_mul, mul_comm (mass μ O σ)]
  exact ⟨le_rfl, le_rfl⟩

/-- The chain rule. -/
theorem Dec.chain (hμ : ∀ σ, 0 < μ σ) {O P U W : Finset Site} {K₁ K₂ : ℝ} (h₁ : Dec μ O P W K₁)
    (h₂ : Dec μ (O ∪ P) U W K₂) : Dec μ O (P ∪ U) W (K₁ + K₂) := fun σ => by
  obtain ⟨l₁, u₁⟩ := h₁ σ
  obtain ⟨l₂, u₂⟩ := h₂ σ
  rw [← union_assoc O P U]
  have a := mass_pos hμ (O ∪ P) σ
  have b := mass_pos hμ (O ∪ P ∪ U ∪ W) σ
  have c := mass_pos hμ (O ∪ P ∪ U) σ
  have d := mass_pos hμ (O ∪ P ∪ W) σ
  have e := mass_pos hμ O σ
  have f := mass_pos hμ (O ∪ W) σ
  generalize mass μ (O ∪ P) σ = a' at *
  generalize mass μ (O ∪ P ∪ U ∪ W) σ = b' at *
  generalize mass μ (O ∪ P ∪ U) σ = c' at *
  generalize mass μ (O ∪ P ∪ W) σ = d' at *
  generalize mass μ O σ = e' at *
  generalize mass μ (O ∪ W) σ = f' at *
  have had := mul_pos a d
  constructor
  · refine le_of_mul_le_mul_right ?_ had
    have h := mul_le_mul l₂ l₁ (by positivity) (by positivity)
    calc Real.exp (-(K₁ + K₂)) * (c' * f') * (a' * d')
        = Real.exp (-K₂) * (c' * d') * (Real.exp (-K₁) * (a' * f')) := by
          rw [neg_add, Real.exp_add]; ring
      _ ≤ b' * a' * (d' * e') := h
      _ = b' * e' * (a' * d') := by ring
  · refine le_of_mul_le_mul_right ?_ had
    have h := mul_le_mul u₂ u₁ (by positivity) (by positivity)
    calc b' * e' * (a' * d') = b' * a' * (d' * e') := by ring
      _ ≤ Real.exp K₂ * (c' * d') * (Real.exp K₁ * (a' * f')) := h
      _ = Real.exp (K₁ + K₂) * (c' * f') * (a' * d') := by rw [Real.exp_add]; ring

/-- The chain rule for finitely many pieces. -/
theorem dec_biUnion (hμ : ∀ σ, 0 < μ σ) {κ : Type*} [DecidableEq κ] {O W : Finset Site} (T : κ → Finset Site) {K : ℝ}
    (s : Finset κ) (h : ∀ k ∈ s, ∀ R ⊆ (s.erase k).biUnion T, Dec μ (O ∪ R) (T k) W K) :
    Dec μ O (s.biUnion T) W (s.card * K) := by
  induction s using Finset.induction_on with
  | empty => simpa using dec_empty (μ := μ) O W
  | @insert k s hk ih =>
    rw [biUnion_insert, union_comm, card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine Dec.chain hμ (ih fun j hj R hR => ?_) ?_
    · exact h j (mem_insert_of_mem hj) R (hR.trans (biUnion_subset_biUnion_of_subset_left T
        (erase_subset_erase j (subset_insert k s))))
    · exact h k (mem_insert_self k s) _ (by rw [erase_insert hk])

/-- The probability that the spins in `P` agree with `σ`, given the spins of `τ` outside `I`. -/
def condMass (μ : Config Λ → ℝ) (I : Finset Site) (τ : Config Λ) (P : Finset Site) (σ : Config Λ) : ℝ :=
  ∑ ρ ∈ agree P σ, condMeasure μ I τ ρ

/-- Averaging over the spins outside `I`. -/
theorem mass_eq_average (hμ : ∀ σ, 0 < μ σ) {S P I : Finset Site} (hSI : Disjoint S I) (σ : Config Λ) :
    mass μ (S ∪ P) σ = ∑ τ ∈ agree S σ, μ τ * condMass μ I τ P σ := by
  classical
  have ht := h2_tower μ hμ I fun τ => if τ ∈ agree (S ∪ P) σ then (1 : ℝ) else 0
  have hl : mass μ (S ∪ P) σ = ∑ τ, μ τ * if τ ∈ agree (S ∪ P) σ then (1 : ℝ) else 0 := by
    simp only [mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, mass]
  rw [hl, ← ht, ← sum_filter_add_sum_filter_not univ (· ∈ agree S σ), filter_mem_eq_inter, univ_inter]
  have hS : ∀ τ ρ : Config Λ, ρ ∈ fiber I τ → (ρ ∈ agree S σ ↔ τ ∈ agree S σ) := fun τ ρ hρ => by
    have h : ∀ x : Λ, (x : Site) ∈ S → ρ x = τ x := fun x hx =>
      (h4_mem_fiber_iff I τ ρ).mp hρ x (disjoint_left.mp hSI hx)
    rw [mem_agree, mem_agree]
    exact forall₂_congr fun x hx => by rw [h x hx]
  have hz : ∑ τ ∈ univ.filter (fun τ => ¬ τ ∈ agree S σ),
      μ τ * ∑ ρ, condMeasure μ I τ ρ * (if ρ ∈ agree (S ∪ P) σ then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun τ hτ => ?_
    rw [sum_eq_zero fun ρ _ => ?_, mul_zero]
    by_cases hρ : ρ ∈ fiber I τ
    · rw [ite_eq_right_iff.mpr fun h => absurd ((hS τ ρ hρ).mp ((agree_union S P σ ρ).mp h).1) (mem_filter.mp hτ).2, mul_zero]
    · rw [h2_condMeasure_of_not_mem μ hρ, zero_mul]
  rw [hz, add_zero]
  refine sum_congr rfl fun τ hτ => ?_
  congr 1
  rw [condMass, ← sum_filter_add_sum_filter_not univ (· ∈ agree P σ), filter_mem_eq_inter, univ_inter]
  have hz' : ∑ ρ ∈ univ.filter (fun ρ => ¬ ρ ∈ agree P σ),
      condMeasure μ I τ ρ * (if ρ ∈ agree (S ∪ P) σ then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun ρ hρ => by
      rw [ite_eq_right_iff.mpr fun h => absurd ((agree_union S P σ ρ).mp h).2 (mem_filter.mp hρ).2, mul_zero]
  rw [hz', add_zero]
  refine sum_congr rfl fun ρ hP => ?_
  by_cases hρ : ρ ∈ fiber I τ
  · rw [ite_eq_left ((agree_union S P σ ρ).mpr ⟨(hS τ ρ hρ).mpr hτ, hP⟩), mul_one]
  · rw [h2_condMeasure_of_not_mem μ hρ, zero_mul]

theorem condMass_nonneg (hμ : ∀ σ, 0 < μ σ) (I : Finset Site) (τ : Config Λ) (P : Finset Site) (σ : Config Λ) :
    0 ≤ condMass μ I τ P σ := sum_nonneg fun ρ _ => h6_condMeasure_nonneg μ (fun σ => (hμ σ).le) I τ ρ

/-- If the law of `P` given the spins outside `I` changes at most by the factor `exp K` when the spins outside `I` and `O` change,
then `P` and `W` decouple given `O`, for every `W` outside `I`. -/
theorem dec_of_average (hμ : ∀ σ, 0 < μ σ) {O P I W : Finset Site} {K : ℝ} (hOI : Disjoint O I) (hWI : Disjoint W I)
    (h : ∀ σ τ τ' : Config Λ, τ ∈ agree O σ → τ' ∈ agree O σ → condMass μ I τ P σ ≤ Real.exp K * condMass μ I τ' P σ) :
    Dec μ O P W K := fun σ => by
  have hOW : Disjoint (O ∪ W) I := disjoint_union_left.mpr ⟨hOI, hWI⟩
  have hswap : O ∪ P ∪ W = O ∪ W ∪ P := union_right_comm O P W
  have key : ∀ S S' : Finset Site, O ⊆ S → O ⊆ S' → Disjoint S I → Disjoint S' I →
      mass μ (S ∪ P) σ * mass μ S' σ ≤ Real.exp K * (mass μ (S' ∪ P) σ * mass μ S σ) := by
    intro S S' hS hS' hSI hSI'
    have hsub : ∀ {R : Finset Site}, O ⊆ R → ∀ τ ∈ agree R σ, τ ∈ agree O σ := fun {R} hR τ hτ =>
      mem_agree.mpr fun x hx => mem_agree.mp hτ x (hR hx)
    rw [mass_eq_average hμ hSI, mass_eq_average hμ hSI', mass, mass, sum_mul_sum, sum_mul_sum, sum_comm, mul_sum]
    refine sum_le_sum fun τ' hτ' => ?_
    rw [mul_sum]
    refine sum_le_sum fun τ hτ => ?_
    have := h σ τ τ' (hsub hS τ hτ) (hsub hS' τ' hτ')
    calc μ τ * condMass μ I τ P σ * μ τ' = μ τ * μ τ' * condMass μ I τ P σ := by ring
      _ ≤ μ τ * μ τ' * (Real.exp K * condMass μ I τ' P σ) :=
          mul_le_mul_of_nonneg_left this (mul_pos (hμ τ) (hμ τ')).le
      _ = Real.exp K * (μ τ' * condMass μ I τ' P σ * μ τ) := by ring
  rw [hswap]
  constructor
  · have := key O (O ∪ W) subset_rfl subset_union_left hOI hOW
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos K)]
    exact this
  · exact key (O ∪ W) O subset_union_left subset_rfl hOW hOI

end

end CriticalGlauber
