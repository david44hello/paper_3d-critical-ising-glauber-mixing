-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import CriticalGlauber.Proofs.Poincare
import CriticalGlauber.Proofs.Entropy
import CriticalGlauber.Proofs.Mixing

/-!
# Proof of the Standalone `CriticalIsingMixing` Comparison Theorem

Proves `CriticalIsingMixing.critical_3d_ising_glauber_mixing` with zero
top-level custom definitions, zero open proofs, and only Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) by privately importing the
proof modules `CriticalGlauber.Proofs.Poincare`, `CriticalGlauber.Proofs.Entropy`,
and `CriticalGlauber.Proofs.Mixing`.
-/

@[expose] public section

namespace CriticalIsingMixing

open Finset

/-- Conditional polynomial mixing of 3D Ising heat-bath Glauber dynamics on
finite box subsets (Theorem 1.1(1)–(3)), given `HuangDecoupling βc` as an
explicit hypothesis, with three separate existential exponents `C`:
1. Spectral gap `L^(-C) ≤ spectralGap μ` for nonempty `Λ` in a box of side `L ≥ 2`.
2. Modified log-Sobolev inequality `Ent_μ(f) ≤ L^C 𝓔(f, log f)` for `f > 0`
   on every finite `Λ` in a box of side `L ≥ 2` (allowing empty `Λ`).
3. Worst-start total-variation mixing `|(P_t f)(σ) - μ[f]| ≤ 1/4` for nonempty
   `Λ` in a box of side `L ≥ 2`, all `t ≥ L^C`, all `0 ≤ f ≤ 1`, and all `σ`. -/
theorem critical_3d_ising_glauber_mixing :
    let Site : Type := Fin 3 → ℤ
    let unitVec (i : Fin 3) : Site := Pi.single i 1
    let spin (b : Bool) : ℝ := if b then 1 else -1
    let supDist (x y : Site) : ℕ := Finset.univ.sup fun i : Fin 3 => (x i - y i).natAbs
    let InBox (Λ : Finset Site) (a : Site) (L : ℕ) : Prop :=
      ∀ x ∈ Λ, ∀ i : Fin 3, a i ≤ x i ∧ x i < a i + L
    let Couplings : Type := Site → Fin 3 → ℝ
    let CouplingsBetween (J : Couplings) (β : ℝ) : Prop :=
      ∀ (x : Site) (i : Fin 3), 0 ≤ J x i ∧ J x i ≤ β
    let Config (Λ : Finset Site) : Type := Λ → Bool
    let extend {Λ : Finset Site} (σ : Config Λ) (η : Site → Bool) : Site → Bool :=
      fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else η x
    let edgeBases (Λ : Finset Site) (i : Fin 3) : Finset Site :=
      Λ ∪ Λ.image fun y => y - unitVec i
    let isingWeight (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
        (σ : Config Λ) : ℝ :=
      Real.exp ((∑ i : Fin 3, ∑ x ∈ edgeBases Λ i,
          J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))) +
        ∑ x ∈ Λ, h x * spin (extend σ η x))
    let isingMeasure (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
        (σ : Config Λ) : ℝ :=
      isingWeight Λ J h η σ / ∑ τ : Config Λ, isingWeight Λ J h η τ
    let expect {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
      ∑ σ, μ σ * f σ
    let variance {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
      expect μ fun σ => (f σ - expect μ f) ^ 2
    let covariance {Λ : Finset Site} (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) : ℝ :=
      expect μ fun σ => (f σ - expect μ f) * (g σ - expect μ g)
    let entropy {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
      expect μ (fun σ => f σ * Real.log (f σ)) - expect μ f * Real.log (expect μ f)
    let fiber {Λ : Finset Site} (A : Finset Site) (σ : Config Λ) : Finset (Config Λ) :=
      Finset.univ.filter fun τ => ∀ x : Λ, (x : Site) ∉ A → τ x = σ x
    let condMeasure {Λ : Finset Site} (μ : Config Λ → ℝ) (A : Finset Site)
        (σ τ : Config Λ) : ℝ :=
      if τ ∈ fiber A σ then μ τ / ∑ ρ ∈ fiber A σ, μ ρ else 0
    let dirichletForm {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
      ∑ x ∈ Λ, expect μ fun σ => variance (condMeasure μ {x} σ) f
    let dirichletPair {Λ : Finset Site} (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) : ℝ :=
      ∑ x ∈ Λ, expect μ fun σ => covariance (condMeasure μ {x} σ) f g
    let spectralGap {Λ : Finset Site} (μ : Config Λ → ℝ) : ℝ :=
      ⨅ f : {f : Config Λ → ℝ // variance μ f ≠ 0}, dirichletForm μ f.1 / variance μ f.1
    let heatBathStep {Λ : Finset Site} (μ : Config Λ → ℝ) (f : Config Λ → ℝ)
        (σ : Config Λ) : ℝ :=
      (∑ x ∈ Λ, expect (condMeasure μ {x} σ) f) / (Λ.card : ℝ)
    let heatBathSemigroup {Λ : Finset Site} (μ : Config Λ → ℝ) (t : ℝ) (f : Config Λ → ℝ)
        (σ : Config Λ) : ℝ :=
      ∑' k : ℕ, Real.exp (-((Λ.card : ℝ) * t)) * ((Λ.card : ℝ) * t) ^ k / (k.factorial : ℝ) *
        (heatBathStep μ)^[k] f σ
    let marginalProb {Λ : Finset Site} (μ : Config Λ → ℝ) (B : Finset Site)
        (b : Site → Bool) : ℝ :=
      ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ => ∀ x : Λ, (x : Site) ∈ B → σ x = b x), μ σ
    let jointProb {Λ : Finset Site} (μ : Config Λ → ℝ) (B D : Finset Site)
        (b e : Site → Bool) : ℝ :=
      ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ =>
          (∀ x : Λ, (x : Site) ∈ B → σ x = b x) ∧ (∀ x : Λ, (x : Site) ∈ D → σ x = e x)), μ σ
    let HuangDecoupling (βc : ℝ) : Prop :=
      ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ C₁ → ∃ K : ℝ,
        ∀ (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool),
          CouplingsBetween J βc →
          ∀ B D : Finset Site, B ⊆ Λ → D ⊆ Λ →
          ∀ ℓ : ℝ, 1 ≤ ℓ →
            (∀ x ∈ B, ∀ y ∈ B, (supDist x y : ℝ) ≤ C₁ * ℓ) →
            (∀ x ∈ B, ∀ y ∈ D, c₁ * ℓ ≤ (supDist x y : ℝ)) →
            ∀ b e : Site → Bool, 0 < jointProb (isingMeasure Λ J h η) B D b e →
              |Real.log (jointProb (isingMeasure Λ J h η) B D b e /
                  (marginalProb (isingMeasure Λ J h η) B b *
                    marginalProb (isingMeasure Λ J h η) D e))| ≤ K
    ∀ (βc : ℝ), HuangDecoupling βc →
      (∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
          (L : ℝ) ^ (-C) ≤ spectralGap (isingMeasure Λ J h η)) ∧
      (∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
          ∀ f : Config Λ → ℝ, (∀ σ, 0 < f σ) →
            entropy (isingMeasure Λ J h η) f ≤
              (L : ℝ) ^ C * dirichletPair (isingMeasure Λ J h η) f (fun σ => Real.log (f σ))) ∧
      (∃ C : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J βc →
          ∀ t : ℝ, (L : ℝ) ^ C ≤ t → ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) →
            ∀ σ : Config Λ,
              |heatBathSemigroup (isingMeasure Λ J h η) t f σ - expect (isingMeasure Λ J h η) f| ≤
                1 / 4) := by
  exact fun βc hHuang =>
    ⟨CriticalGlauber.thm_1_1_1_proof βc hHuang,
      CriticalGlauber.thm_1_1_2_proof βc hHuang,
      CriticalGlauber.thm_1_1_3_proof βc hHuang⟩

end CriticalIsingMixing
