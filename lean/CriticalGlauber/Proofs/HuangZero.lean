-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Defs.Basic
public import CriticalGlauber.Defs.Huang
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Complex.Exponential

/-!
# The decoupling estimate holds at zero coupling

When every coupling vanishes, the Ising measure is a product measure over the sites of `Λ`:
the spin at `x` is `+1` with probability `e^{h_x} / (e^{h_x} + e^{-h_x})`, independently of the
other spins. The probability that the spins agree with a given assignment on a set of sites is
then the product of the one-site probabilities over that set. For disjoint `B` and `D` the joint
probability of an assignment on `B` and one on `D` is therefore the product of the two marginal
probabilities, every ratio in the decoupling estimate equals `1`, its logarithm is `0`, and the
estimate holds with constant `K = 0`. The distance hypothesis forces `B` and `D` to be disjoint,
since the distance from a site to itself is `0`.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

/-- The probability of the spin value `s` at a single site with field `a` when all couplings
vanish: `e^{a s} / (e^{a} + e^{-a})`. -/
noncomputable def h3_siteProb (a : ℝ) (s : Bool) : ℝ :=
  Real.exp (a * spin s) / (Real.exp (a * spin true) + Real.exp (a * spin false))

lemma h3_siteProb_add (a : ℝ) : h3_siteProb a true + h3_siteProb a false = 1 := by
  unfold h3_siteProb
  rw [← add_div, div_self (by positivity)]

/-- Under a product measure on `ι → Bool`, the probability that the spins agree with `w` on the
sites satisfying `P` is the product over those sites of the one-site probabilities. -/
lemma h3_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → Bool → ℝ)
    (hq : ∀ x, q x true + q x false = 1) (μ : (ι → Bool) → ℝ)
    (hμ : ∀ σ, μ σ = ∏ x, q x (σ x)) (P : ι → Prop) [DecidablePred P] (w : ι → Bool)
    (p : (ι → Bool) → Prop) [DecidablePred p] (hp : ∀ σ, p σ ↔ ∀ x, P x → σ x = w x) :
    ∑ σ ∈ univ.filter p, μ σ = ∏ x, if P x then q x (w x) else 1 := by
  set g : ∀ x : ι, Bool → ℝ := fun x s => if P x → s = w x then q x s else 0 with hg
  have hsite : ∀ x, ∑ s, g x s = if P x then q x (w x) else 1 := by
    intro x
    rw [Fintype.sum_bool]
    by_cases hPx : P x
    · cases hw : w x <;> simp [hg, hPx, hw]
    · simp [hg, hPx, hq x]
  have hpoint : ∀ σ : ι → Bool, (if p σ then μ σ else 0) = ∏ x, g x (σ x) := by
    intro σ
    simp only [hg]
    rw [Fintype.prod_ite_zero, hμ σ]
    exact if_congr (hp σ) rfl rfl
  rw [sum_filter, Fintype.sum_congr _ _ hpoint, ← Fintype.prod_sum]
  exact Fintype.prod_congr _ _ hsite

lemma h3_couplings_zero {J : Couplings} (hJ : CouplingsBetween J 0) (x : Site) (i : Fin 3) :
    J x i = 0 :=
  le_antisymm (hJ x i).2 (hJ x i).1

lemma h3_isingWeight_eq {Λ : Finset Site} {J : Couplings} (hJ : CouplingsBetween J 0)
    (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    isingWeight Λ J h η σ = ∏ x : Λ, Real.exp (h x * spin (σ x)) := by
  unfold isingWeight isingEnergy
  simp only [h3_couplings_zero hJ, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Real.exp_sum, ← Finset.prod_coe_sort Λ]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp [extend, x.2]

lemma h3_isingMeasure_eq {Λ : Finset Site} {J : Couplings} (hJ : CouplingsBetween J 0)
    (h : Site → ℝ) (η : Site → Bool) (σ : Config Λ) :
    isingMeasure Λ J h η σ = ∏ x : Λ, h3_siteProb (h x) (σ x) := by
  unfold isingMeasure
  simp only [h3_isingWeight_eq hJ]
  have hZ : ∑ τ : Config Λ, ∏ x : Λ, Real.exp (h x * spin (τ x)) =
      ∏ x : Λ, ∑ s : Bool, Real.exp (h x * spin s) :=
    (Fintype.prod_sum fun (x : Λ) (s : Bool) => Real.exp (h x * spin s)).symm
  rw [hZ, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  rfl

lemma h3_disjoint {B D : Finset Site} {c₁ ℓ : ℝ} (hc₁ : 0 < c₁) (hℓ : 1 ≤ ℓ)
    (hdist : ∀ x ∈ B, ∀ y ∈ D, c₁ * ℓ ≤ (supDist x y : ℝ)) : ∀ x ∈ B, x ∉ D := by
  intro x hxB hxD
  have hxx := hdist x hxB x hxD
  have h0 : supDist x x = 0 := by simp [supDist]
  rw [h0, Nat.cast_zero] at hxx
  nlinarith

lemma h3_joint_eq {Λ : Finset Site} {J : Couplings} (hJ : CouplingsBetween J 0)
    (h : Site → ℝ) (η : Site → Bool) {B D : Finset Site} (hBD : ∀ x ∈ B, x ∉ D)
    (b e : Site → Bool) :
    jointProb (isingMeasure Λ J h η) B D b e =
      marginalProb (isingMeasure Λ J h η) B b * marginalProb (isingMeasure Λ J h η) D e := by
  have hq : ∀ x : Λ, h3_siteProb (h x) true + h3_siteProb (h x) false = 1 :=
    fun x => h3_siteProb_add _
  have hμ : ∀ σ : Config Λ, isingMeasure Λ J h η σ = ∏ x : Λ, h3_siteProb (h x) (σ x) :=
    h3_isingMeasure_eq hJ h η
  unfold jointProb marginalProb
  rw [h3_cylinder _ hq _ hμ (fun x : Λ => (x : Site) ∈ B ∨ (x : Site) ∈ D)
      (fun x : Λ => if (x : Site) ∈ B then b x else e x) _ ?hjoint,
    h3_cylinder _ hq _ hμ (fun x : Λ => (x : Site) ∈ B) (fun x : Λ => b x) _ (fun _ => Iff.rfl),
    h3_cylinder _ hq _ hμ (fun x : Λ => (x : Site) ∈ D) (fun x : Λ => e x) _ (fun _ => Iff.rfl),
    ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hxB : (x : Site) ∈ B
    · simp [hxB, hBD _ hxB]
    · by_cases hxD : (x : Site) ∈ D <;> simp [hxB, hxD]
  case hjoint =>
    intro σ
    constructor
    · rintro ⟨hb, he⟩ x hx
      by_cases hxB : (x : Site) ∈ B
      · simp [hxB, hb x hxB]
      · simp only [hxB, ite_false]
        exact he x (hx.resolve_left hxB)
    · intro hσ
      refine ⟨fun x hxB => ?_, fun x hxD => ?_⟩
      · simpa [hxB] using hσ x (Or.inl hxB)
      · have hxB : (x : Site) ∉ B := fun hxB => hBD _ hxB hxD
        simpa [hxB] using hσ x (Or.inr hxD)

/-- The hypothesis `HuangDecoupling βc` holds at `βc = 0`, with constant `K = 0`. -/
theorem huangDecoupling_zero_proof : HuangDecoupling 0 := by
  intro c₁ C₁ hc₁ _
  refine ⟨0, ?_⟩
  intro Λ J h η hJ B D _ _ ℓ hℓ _ hdist b e hpos
  rw [h3_joint_eq hJ h η (h3_disjoint hc₁ hℓ hdist) b e] at hpos ⊢
  rw [div_self hpos.ne', Real.log_one, abs_zero]

end CriticalGlauber
