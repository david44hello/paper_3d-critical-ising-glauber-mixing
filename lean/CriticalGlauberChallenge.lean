-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Glauber dynamics for the critical Ising model on `ℤ³`: the compared statements

The definitions come first, with the same text as in `CriticalGlauber/Definitions.lean`.  The theorems follow with open
proofs, in the order of the paper.  The library `CriticalGlauber` proves them under the same names.  Mathlib is the only
import.

The model is the nearest-neighbour Ising model on `ℤ³`, and the dynamics draws the spin at each site at rate one from
its conditional law (heat bath).

* **Theorem 1.1:** for couplings in `[0, β_c]` the dynamics in every nonempty subset of a box of side `L ≥ 2`, and in the
  periodic box of side `L`, mixes in a time that is polynomial in `L`, for every field and every boundary condition.
  `mixing_of_decoupling` is the same theorem for couplings in `[0, β]`, for every number `β` with the decoupling estimate.
* **Theorem 4.1 and Corollary 4.6:** with all couplings `β_c` and without a field the spectral gap is at most a constant times
  `R⁻²` in the cube `Q_R`, `R ≥ 1`, with free boundary, and at most a constant times `L⁻²` in the periodic box, `L ≥ 1`.
* **Theorem 5.1:** the bounds of Theorem 1.1 for couplings in `[0, β_c + t]` with small `t > 0`, with
  `C (2 + L)^C exp (C (L / N(t))²)` in place of `L^C`.
* **Corollary 6.2:** in the critical dynamics on `ℤ³` without a field the law of the spins in every finite set converges at a
  polynomial rate from every initial configuration.

The hypotheses are printed results.  `HuangDecoupling`, `PairAverageBound`, `AverageRatioBound` and `PlusBoundaryBound`
are results of T. C. Huang, Hexagon 2612.02399v1, on the equilibrium model.  `DisorderedExponents` and
`OrderedEstimates` are results of two earlier papers of the author, and only Theorem 5.1 and the theorem after it use
them.  None of these results is about dynamics.  Each theorem names the ones that it uses.  No step of the paper itself
is a hypothesis.  In `mixing_of_decoupling` the decoupling estimate is a hypothesis on the number `β`.  Huang's result
is the case `β = β_c`, for other `β` the estimate is a condition.

Conventions of Lean: `limUnder` has an arbitrary value if there is no limit.  The limits in `pairCorr` (for `β ≥ 0`) and
in `correlationLength` (for `β > 0`) exist, and the library proves it.  Corollary 6.2 says that the limit in
`latticeDynamics` exists for `β = β_c`, continuous functions and `t ≥ 0`.  `x / 0` and `log 0` are `0`, and so is the
infimum of the empty set.

The comments on the definitions describe their use in the theorems: for laws with positive weights and total mass one,
such as `isingMeasure` and `torusMeasure`, for sets of sites inside `Λ`, and for `β ≥ 0`, `L ≥ 1`, `r ≥ 1` and `t ≥ 0`.
Elsewhere Lean gives a value, too, but the comment need not fit it.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

/-! ### Finite Ising models with a coupling for every bond -/

/-- A site of the cubic lattice `ℤ³`. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The unit vector `e_i` of `ℤ³`. -/
def unitVec (i : Fin 3) : Site := Pi.single i 1

/-- The spin `±1` of a Boolean value: `true ↦ +1`, `false ↦ -1`. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The `ℓ^∞` distance `max_i |x_i - y_i|` between two sites. -/
def supDist (x y : Site) : ℕ := Finset.univ.sup fun i : Fin 3 => (x i - y i).natAbs

/-- `Λ` lies in the box `∏_i [a_i, a_i + L)` of side `L`. -/
def InBox (Λ : Finset Site) (a : Site) (L : ℕ) : Prop :=
  ∀ x ∈ Λ, ∀ i : Fin 3, a i ≤ x i ∧ x i < a i + L

/-- Nearest-neighbour couplings: `J x i` is the coupling of the edge `{x, x + e_i}`. -/
abbrev Couplings : Type := Site → Fin 3 → ℝ

/-- Every coupling lies in `[0, β]`. -/
def CouplingsBetween (J : Couplings) (β : ℝ) : Prop := ∀ (x : Site) (i : Fin 3), 0 ≤ J x i ∧ J x i ≤ β

/-- Spin configurations on a finite set `Λ` of sites. -/
abbrev Config (Λ : Finset Site) : Type := Λ → Bool

/-- The full configuration equal to `σ` on `Λ` and to the boundary condition `η` off `Λ`. -/
def extend {Λ : Finset Site} (σ : Config Λ) (η : Site → Bool) : Site → Bool :=
  fun x => if hx : x ∈ Λ then σ ⟨x, hx⟩ else η x

/-- The base points `x` of the edges `{x, x + e_i}` in direction `i` that meet `Λ`. -/
def edgeBases (Λ : Finset Site) (i : Fin 3) : Finset Site :=
  Λ ∪ Λ.image fun y => y - unitVec i

/-- The exponent of the Ising weight: the sum of `J_xy σ_x σ_y` over the edges meeting `Λ`
(with the boundary condition `η` off `Λ`) plus `∑_{x ∈ Λ} h_x σ_x`. -/
def isingEnergy (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  (∑ i : Fin 3, ∑ x ∈ edgeBases Λ i,
      J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))) +
    ∑ x ∈ Λ, h x * spin (extend σ η x)

/-- The unnormalized Ising weight `exp(isingEnergy)`. -/
noncomputable def isingWeight (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  Real.exp (isingEnergy Λ J h η σ)

/-- The Ising measure `μ^η_{Λ,J,h}` on configurations of `Λ`. -/
noncomputable def isingMeasure (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)
    (σ : Config Λ) : ℝ :=
  isingWeight Λ J h η σ / ∑ τ : Config Λ, isingWeight Λ J h η τ

section Generic

variable {Ω : Type*} [Fintype Ω]

/-- The mean `∑_ω μ(ω) f(ω)` of `f` under the weights `μ`. -/
def expect (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- The variance of `f` under the weights `μ`. -/
def variance (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := expect μ fun ω => (f ω - expect μ f) ^ 2

end Generic

variable {Λ : Finset Site}

/-- The configurations that agree with `σ` at every site of `Λ` outside `A`. -/
def fiber (A : Finset Site) (σ : Config Λ) : Finset (Config Λ) :=
  Finset.univ.filter fun τ => ∀ x : Λ, (x : Site) ∉ A → τ x = σ x

/-- The conditional law of `μ` given the spins of `σ` at the sites of `Λ` outside `A`. -/
noncomputable def condMeasure (μ : Config Λ → ℝ) (A : Finset Site) (σ : Config Λ) (τ : Config Λ) : ℝ :=
  if τ ∈ fiber A σ then μ τ / ∑ ρ ∈ fiber A σ, μ ρ else 0

/-- The conditional variance `Var_A(f) = Var_μ(f | σ_{Λ ∖ A})`, evaluated at `σ`. -/
noncomputable def condVar (μ : Config Λ → ℝ) (A : Finset Site) (f : Config Λ → ℝ) (σ : Config Λ) : ℝ :=
  variance (condMeasure μ A σ) f

/-- The heat-bath Dirichlet form `𝓔(f, f) = ∑_{x ∈ Λ} μ[Var_x(f)]`. -/
noncomputable def dirichletForm (μ : Config Λ → ℝ) (f : Config Λ → ℝ) : ℝ :=
  ∑ x ∈ Λ, expect μ (condVar μ {x} f)

/-- The spectral gap of heat-bath Glauber dynamics for `μ`: the infimum of
`𝓔(f, f) / Var_μ(f)` over all `f` with `Var_μ(f) ≠ 0`.  For empty `Λ` there is no such `f`, and Lean gives `0`. -/
noncomputable def spectralGap (μ : Config Λ → ℝ) : ℝ :=
  ⨅ f : {f : Config Λ → ℝ // variance μ f ≠ 0}, dirichletForm μ f.1 / variance μ f.1

/-- `a` is a function of the spins on `U` alone (it is `𝓕_U`-measurable). -/
def DependsOn (U : Finset Site) (a : Config Λ → ℝ) : Prop :=
  ∀ σ τ : Config Λ, (∀ x : Λ, (x : Site) ∈ U → σ x = τ x) → a σ = a τ

/-- The probability under `μ` that the spins on `B ⊆ Λ` equal `b`. -/
def marginalProb (μ : Config Λ → ℝ) (B : Finset Site) (b : Site → Bool) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ => ∀ x : Λ, (x : Site) ∈ B → σ x = b x), μ σ

/-- The probability under `μ` that the spins equal `b` on `B ⊆ Λ` and `e` on `D ⊆ Λ`. -/
def jointProb (μ : Config Λ → ℝ) (B D : Finset Site) (b e : Site → Bool) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Config Λ =>
      (∀ x : Λ, (x : Site) ∈ B → σ x = b x) ∧ (∀ x : Λ, (x : Site) ∈ D → σ x = e x)), μ σ

/-! ### Entropy -/

section Generic

variable {Ω : Type*} [Fintype Ω]

/-- The entropy `Ent_μ(f) = μ[f log f] - μ[f] log μ[f]` of `f ≥ 0`. -/
noncomputable def entropy (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  expect μ (fun ω => f ω * Real.log (f ω)) - expect μ f * Real.log (expect μ f)

/-- The covariance of `f` and `g` under the weights `μ`. -/
def covariance (μ : Ω → ℝ) (f g : Ω → ℝ) : ℝ :=
  expect μ fun ω => (f ω - expect μ f) * (g ω - expect μ g)

end Generic

/-- The conditional covariance `Cov_A(f, g) = Cov_μ(f, g | σ_{Λ ∖ A})`, evaluated at `σ`. -/
noncomputable def condCov (μ : Config Λ → ℝ) (A : Finset Site) (f g : Config Λ → ℝ)
    (σ : Config Λ) : ℝ :=
  covariance (condMeasure μ A σ) f g

/-- The heat-bath Dirichlet form `𝓔(f, g) = ∑_{x ∈ Λ} μ[Cov_x(f, g)]`. -/
noncomputable def dirichletPair (μ : Config Λ → ℝ) (f g : Config Λ → ℝ) : ℝ :=
  ∑ x ∈ Λ, expect μ (condCov μ {x} f g)

/-! ### Heat-bath Glauber dynamics -/

/-- One step of the uniform-site heat-bath chain acting on functions:
`(heatBathStep μ f)(σ) = |Λ|⁻¹ ∑_{x ∈ Λ} E_μ[f | σ off x]`. -/
noncomputable def heatBathStep (μ : Config Λ → ℝ) (f : Config Λ → ℝ) (σ : Config Λ) : ℝ :=
  (∑ x ∈ Λ, expect (condMeasure μ {x} σ) f) / (Λ.card : ℝ)

/-- The heat-bath Glauber semigroup at time `t` (rate one per site):
`P_t f = ∑_k e^{-nt} (nt)^k / k! · (heatBathStep μ)^k f` with `n = |Λ|`. -/
noncomputable def heatBathSemigroup (μ : Config Λ → ℝ) (t : ℝ) (f : Config Λ → ℝ)
    (σ : Config Λ) : ℝ :=
  ∑' k : ℕ, Real.exp (-((Λ.card : ℝ) * t)) * ((Λ.card : ℝ) * t) ^ k / (k.factorial : ℝ) *
    (heatBathStep μ)^[k] f σ

/-! ### The decoupling estimate -/

/-- T. C. Huang, Hexagon 2612.02399v1, Corollary 14.7 with §14.4.1 (Theorem 1.2 of the paper), there for the critical coupling:
the decoupling estimate for the Ising measures on finite subsets of `ℤ³` with couplings in `[0, βc]` (the "weakened bonds"),
which may differ from bond to bond, any field and any boundary condition (the "pins").  For all `0 < c₁ ≤ C₁` there
is a constant `K` such that the estimate described at `DecouplingUpTo` holds at every scale `ℓ ≥ 1`.  In `mixing_of_decoupling`
it is a condition on an arbitrary number `βc`. -/
def HuangDecoupling (βc : ℝ) : Prop :=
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

/-- The decoupling estimate for couplings in `[0, β]` at the scales `1 ≤ ℓ ≤ M`, with the constant `K`: if `B` has
diameter at most `C₁ ℓ` and distance at least `c₁ ℓ` from `D`, the logarithm of the joint probability of two assignments
relative to the product of their probabilities is at most `K` in absolute value.  Any field and any boundary condition
are allowed. -/
def DecouplingUpTo (β c₁ C₁ M K : ℝ) : Prop :=
  ∀ (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J β →
    ∀ B D : Finset Site, B ⊆ Λ → D ⊆ Λ → ∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ M →
      (∀ x ∈ B, ∀ y ∈ B, (supDist x y : ℝ) ≤ C₁ * ℓ) → (∀ x ∈ B, ∀ y ∈ D, c₁ * ℓ ≤ (supDist x y : ℝ)) →
      ∀ b e : Site → Bool, 0 < jointProb (isingMeasure Λ J h η) B D b e →
        |Real.log (jointProb (isingMeasure Λ J h η) B D b e /
          (marginalProb (isingMeasure Λ J h η) B b * marginalProb (isingMeasure Λ J h η) D e))| ≤ K

/-! ### The periodic box, and the bounds of Theorem 1.1 -/

/-- The sites `[0, L)³`, which for `L ≥ 1` represent the periodic box `𝕋_L = (ℤ / L ℤ)³`. -/
def torusBox (L : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ico 0 (L : ℤ)

/-- The periodic continuation of a configuration of `[0, L)³` to `ℤ³`. -/
def periodic (L : ℕ) (σ : Config (torusBox L)) : Site → Bool :=
  fun x => extend σ (fun _ => true) fun i => x i % (L : ℤ)

/-- The exponent of the Ising weight on `𝕋_L`: for every site `x` and every direction `i` the bond from `x` to its
neighbour `x + e_i` modulo `L`, with coupling `J x i`, and the field `h`.  So `𝕋_1` has loops, which do not change
the law, and in `𝕋_2` two bonds join each pair of neighbours. -/
def torusEnergy (L : ℕ) (J : Couplings) (h : Site → ℝ) (σ : Config (torusBox L)) : ℝ :=
  (∑ i : Fin 3, ∑ x ∈ torusBox L, J x i * spin (periodic L σ x) * spin (periodic L σ (x + unitVec i))) +
    ∑ x ∈ torusBox L, h x * spin (periodic L σ x)

/-- The Ising law on the periodic box `𝕋_L` with couplings `J` and field `h`. -/
noncomputable def torusMeasure (L : ℕ) (J : Couplings) (h : Site → ℝ) (σ : Config (torusBox L)) : ℝ :=
  Real.exp (torusEnergy L J h σ) / ∑ τ : Config (torusBox L), Real.exp (torusEnergy L J h τ)

/-- The bounds of Theorem 1.1 with the constant `A`, and the entropy factorization of Proposition 2.2, for the
heat-bath dynamics of a law `μ` on the configurations of `Λ`. -/
structure MixingBounds {Λ : Finset Site} (μ : Config Λ → ℝ) (A : ℝ) : Prop where
  /-- The spectral gap is at least `1 / A`. -/
  gap : A⁻¹ ≤ spectralGap μ
  /-- `Ent_μ(f) ≤ A ∑_x μ[Ent(f | σ off x)]` for every `f ≥ 0`. -/
  factorization : ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) →
    entropy μ f ≤ A * ∑ x ∈ Λ, expect μ fun σ => entropy (condMeasure μ {x} σ) f
  /-- The modified logarithmic Sobolev inequality `Ent_μ(f) ≤ A 𝓔(f, log f)` for every `f > 0`. -/
  logSobolev : ∀ f : Config Λ → ℝ, (∀ σ, 0 < f σ) →
    entropy μ f ≤ A * dirichletPair μ f fun σ => Real.log (f σ)
  /-- From time `A` on, the law of the dynamics from every start `σ` has total variation distance at most `1 / 4`
  from `μ`. -/
  mixing : ∀ t : ℝ, A ≤ t → ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ ∧ f σ ≤ 1) → ∀ σ : Config Λ,
    |heatBathSemigroup μ t f σ - expect μ f| ≤ 1 / 4

/-! ### The infinite lattice: critical coupling, correlations, scales -/

/-- The same coupling `β` for every bond. -/
def uniform (β : ℝ) : Couplings := fun _ _ => β

/-- The coupling `β` for the bonds inside `Λ`, and `0` for the others (free boundary). -/
def inside (β : ℝ) (Λ : Finset Site) : Couplings := fun x i => if x ∈ Λ ∧ x + unitVec i ∈ Λ then β else 0

/-- The sites of maximum norm at most `r`: the cube `Q_r`. -/
def cube (r : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

/-- The sites of maximum norm less than `r`. -/
def openCube (r : ℕ) : Finset Site := Fintype.piFinset fun _ => Finset.Ioo (-(r : ℤ)) r

/-- The Ising law on `Λ` with free boundary, all couplings `β` and no field. -/
noncomputable def freeMeasure (β : ℝ) (Λ : Finset Site) : Config Λ → ℝ :=
  isingMeasure Λ (inside β Λ) (fun _ => 0) fun _ => true

/-- The mean of the central spin, without a field, when all spins at maximum distance `r` are plus. -/
noncomputable def plusMean (β : ℝ) (r : ℕ) : ℝ :=
  expect (isingMeasure (openCube r) (uniform β) (fun _ => 0) fun _ => true) fun σ => spin (extend σ (fun _ => true) 0)

/-- The spontaneous magnetization `m₊(β)` for `β ≥ 0`: the infimum, and so the limit, of the means `plusMean β r`. -/
noncomputable def magnetization (β : ℝ) : ℝ := ⨅ r : ℕ, plusMean β r

/-- The critical coupling `β_c`: the infimum of the couplings `β ≥ 0` with `m₊(β) > 0`.  If there were no such
coupling, Lean would give the value `0`.  Theorem 4.1 has the clause `0 < β_c`, which excludes this. -/
noncomputable def criticalCoupling : ℝ := sInf {β : ℝ | 0 ≤ β ∧ 0 < magnetization β}

/-- The pair correlation `G_β(z) = ⟨σ_0 σ_z⟩` in infinite volume without a field, as the limit over free cubes.
For `β ≥ 0` the limit exists by Griffiths' inequality, and the library proves it. -/
noncomputable def pairCorr (β : ℝ) (z : Site) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => expect (freeMeasure β (cube n)) fun σ =>
    spin (extend σ (fun _ => true) 0) * spin (extend σ (fun _ => true) z)

/-- The normalized sum `A_r = r⁻³ ∑_{|z| ≤ r} G(z)` of the critical pair correlation, for `r ≥ 1`.  As in the paper the sum over
the `(2 r + 1)³` sites of `Q_r` is divided by `r³`. -/
noncomputable def cubeAverage (r : ℕ) : ℝ := (∑ z ∈ cube r, pairCorr criticalCoupling z) / (r : ℝ) ^ 3

/-- The correlation length `ξ(β)`, with `ξ⁻¹ = lim -n⁻¹ log G_β(n e_1)`.  For `β > 0` the limit exists by Griffiths'
inequality, and the library proves it.  It is used for `0 < β < β_c`.  Where the limit is `0`, Lean gives `ξ = 0`, not `∞`. -/
noncomputable def correlationLength (β : ℝ) : ℝ :=
  (Filter.limUnder Filter.atTop fun n : ℕ => -Real.log (pairCorr β ((n : ℤ) • unitVec 0)) / n)⁻¹

/-- The first excess scale of Section 5 at the tolerance `δ`: the least `n ≥ 1` such that
`G_β(z) - G_{β_c}(z) ≥ δ A_n` for some `z` with `|z| = n`.  If there were no such `n`, Lean would give the value `0`.
Theorem 5.1 has a clause that excludes this for `β = β_c + t` with small `t > 0` and `δ ≤ δ₀`. -/
noncomputable def excessScale (δ β : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ z : Site, ‖z‖ = n ∧ δ * cubeAverage n ≤ pairCorr β z - pairCorr criticalCoupling z}

/-! ### The dynamics on the infinite lattice -/

/-- The mean of `F` in the finite set `Λ`, with coupling `β` and no field, given the spins `ξ` outside `Λ`. -/
noncomputable def kernelMean (β : ℝ) (Λ : Finset Site) (F : (Site → Bool) → ℝ) (ξ : Site → Bool) : ℝ :=
  expect (isingMeasure Λ (uniform β) (fun _ => 0) ξ) fun σ => F (extend σ ξ)

/-- An infinite-volume Gibbs measure without a field: for every finite set `Λ` the law inside `Λ`, given the spins
outside, is the finite Ising law with these spins as boundary (the equations of Dobrushin, Lanford and Ruelle). -/
def IsGibbsMeasure (β : ℝ) (μ : MeasureTheory.ProbabilityMeasure (Site → Bool)) : Prop :=
  ∀ (Λ : Finset Site) (F : (Site → Bool) → ℝ), Measurable F → (∃ M, ∀ σ, |F σ| ≤ M) →
    ∫ ξ, kernelMean β Λ F ξ ∂(μ : MeasureTheory.Measure (Site → Bool)) =
      ∫ σ, F σ ∂(μ : MeasureTheory.Measure (Site → Bool))

/-- The heat-bath dynamics that updates only the sites of the cube `Q_n`, with the spins outside frozen at their initial
values: the mean of `F` at time `t` from the initial configuration `ξ`. -/
noncomputable def cubeDynamics (β : ℝ) (n : ℕ) (t : ℝ) (F : (Site → Bool) → ℝ) (ξ : Site → Bool) : ℝ :=
  heatBathSemigroup (isingMeasure (cube n) (uniform β) (fun _ => 0) ξ) t (fun σ => F (extend σ ξ)) fun x => ξ x

/-- The heat-bath dynamics on `ℤ³`, with rate one for each site: `P_t F(ξ)` is the mean of `F` at time `t` from the
initial configuration `ξ`.  It is the limit of the dynamics in the cubes `Q_n`.  Corollary 6.2 says for
`β = β_c` that the limit exists for every continuous `F` and `t ≥ 0`, and it gives the generator on functions of finitely many
spins. -/
noncomputable def latticeDynamics (β t : ℝ) (F : (Site → Bool) → ℝ) (ξ : Site → Bool) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => cubeDynamics β n t F ξ

/-- The entropy factorization of the critical model without a field in the cubes `Q_r`, `r ≥ 2`, with a constant that is at
most a multiple of `r^η`, uniformly in the boundary condition.  This is the choice of `η` before Corollary 6.2. -/
def FactorizationExponent (η : ℝ) : Prop :=
  ∃ A : ℝ, ∀ (r : ℕ) (ξ : Site → Bool), 2 ≤ r → ∀ f : Config (cube r) → ℝ, (∀ σ, 0 ≤ f σ) →
    entropy (isingMeasure (cube r) (uniform criticalCoupling) (fun _ => 0) ξ) f ≤
      A * (r : ℝ) ^ η * ∑ x ∈ cube r, expect (isingMeasure (cube r) (uniform criticalCoupling) (fun _ => 0) ξ) fun σ =>
        entropy (condMeasure (isingMeasure (cube r) (uniform criticalCoupling) (fun _ => 0) ξ) {x} σ) f

/-! ### Printed results on the critical model -/

/-- T. C. Huang, Hexagon 2612.02399v1, (4.20): `G(z)` is comparable to `A_r` for `|z| = r ≥ 1`, in the maximum
norm. -/
def PairAverageBound : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (z : Site) (r : ℕ), 1 ≤ r → ‖z‖ = r →
    c * cubeAverage r ≤ pairCorr criticalCoupling z ∧ pairCorr criticalCoupling z ≤ C * cubeAverage r

/-- T. C. Huang, Hexagon 2612.02399v1, (7.12), with its two exponents `1 < p < q < 3 / 2`: for `1 ≤ r ≤ L` the ratio
`A_r / A_L` lies between constant multiples of `(L / r)^p` and `(L / r)^q`. -/
structure AverageRatioBound (p q : ℝ) : Prop where
  one_lt : 1 < p
  lt : p < q
  lt_three_halves : q < 3 / 2
  ratio : ∃ c C : ℝ, 0 < c ∧ ∀ r L : ℕ, 1 ≤ r → r ≤ L →
    c * ((L : ℝ) / r) ^ p ≤ cubeAverage r / cubeAverage L ∧ cubeAverage r / cubeAverage L ≤ C * ((L : ℝ) / r) ^ q

/-- T. C. Huang, Hexagon 2612.02399v1, Theorem 14.4, the upper bound: the mean of a central spin with plus boundary at
distance `r ≥ 1` is at most a constant times the square root of `A_r`. -/
def PlusBoundaryBound : Prop :=
  ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → plusMean criticalCoupling r ≤ C * √(cubeAverage r)

/-- The author's earlier paper on the disordered phase (Hexagon 2612.03280): Theorem 1.1, the correlation length
`ξ(β_c - t) = t^(-ν + o(1))` as `t ↓ 0` with `ν = 1 / (3 - E)` and `1 < 2 Δ < E < 2.71`, and (1.4), the critical averages
`A_r = r^(-2 Δ + o(1))`.  The number `E = 3 - 1 / ν` is the least positive even scaling dimension of the critical
theory.  That meaning of `E` is not used and not stated here. -/
structure DisorderedExponents (ν Δ : ℝ) : Prop where
  pos : 0 < ν
  one_lt : 1 < 2 * Δ
  lt_energy : 2 * Δ < 3 - 1 / ν
  energy_lt : 3 - 1 / ν < 2.71
  length : Filter.Tendsto (fun t => Real.log (correlationLength (criticalCoupling - t)) / Real.log (1 / t))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds ν)
  average : Filter.Tendsto (fun r : ℕ => Real.log (cubeAverage r) / Real.log r) Filter.atTop (nhds (-(2 * Δ)))

/-- The author's earlier paper on the ordered phase (doi 10.5281/zenodo.25367927), for the coupling `β_c + t` with
small `t > 0` and the exponents `ν`, `Δ` of `DisorderedExponents`:

* `pair`: Lemma 2.1(b), `m₊(β)² ≤ G_β(z)` for every `z`,
* `odds`: Theorem 2.5(iv), its last sentence.  There are `δ₀ > 0` and `c > 0` such that for `0 < δ ≤ δ₀`
  and small `t > 0` the decoupling estimate holds for couplings in `[0, β_c + t]` at every scale `ℓ ≤ c N`, where
  `N = excessScale δ (β_c + t)`, for all `0 < c₁ ≤ C₁`, with a constant that depends only on `c₁` and `C₁`,
* `scale`: Proposition 2.10.  For every `α > 0` there is `δ(α) > 0` such that `N ≥ t^(-ν + α)` for `0 < δ ≤ δ(α)` and small
  `t > 0`,
* `exponent`: Theorem 1.1(i), `m₊(β_c + t) = t^(ν Δ + o(1))`. -/
structure OrderedEstimates (ν Δ : ℝ) : Prop where
  pair : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → ∀ z : Site,
    magnetization (criticalCoupling + t) ^ 2 ≤ pairCorr (criticalCoupling + t) z
  odds : ∃ (δ₀ c : ℝ) (K : ℝ → ℝ → ℝ), 0 < δ₀ ∧ 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      ∀ c₁ C₁ : ℝ, 0 < c₁ → c₁ ≤ C₁ → DecouplingUpTo (criticalCoupling + t) c₁ C₁
        (c * excessScale δ (criticalCoupling + t)) (K c₁ C₁)
  scale : ∀ α : ℝ, 0 < α → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
      t ^ (-ν + α) ≤ (excessScale δ (criticalCoupling + t) : ℝ)
  exponent : Filter.Tendsto (fun t => Real.log (magnetization (criticalCoupling + t)) / Real.log t)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν * Δ))

open Filter Topology MeasureTheory

/-! ### Theorem 1.1: polynomial mixing at the critical coupling -/

/-- **Theorem 1.1 (polynomial mixing at criticality).** There is `C` such that for every `L ≥ 2` the bounds
`MixingBounds` hold with the constant `L^C`

* for the Ising law on every nonempty `Λ` in a box of side `L`, with all couplings in `[0, β_c]`, every field `h` and
  every boundary condition `η` (a free boundary is the case of coupling `0` across the boundary),
* for the Ising law on the periodic box `𝕋_L`, with all couplings in `[0, β_c]` and every field `h`.

Input: `HuangDecoupling` for `β_c`. -/
theorem thm_1_1 (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J criticalCoupling →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J criticalCoupling →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) := by sorry

/-- **Theorem 1.1 for any bound of the couplings.** The proof of Theorem 1.1 uses of `β_c` only the decoupling estimate.
So if `HuangDecoupling β` holds for a number `β`, there is `C` such that for every `L ≥ 2` the bounds `MixingBounds`
hold with the constant `L^C` for all couplings in `[0, β]`, for the nonempty subsets of boxes of side `L` and for `𝕋_L`
as in Theorem 1.1. Theorem 1.1 is the case `β = β_c`, for which Huang proved the estimate. For other `β` the estimate is
a condition, and for `β < 0` there are no such couplings. -/
theorem mixing_of_decoupling {β : ℝ} (hodds : HuangDecoupling β) :
    ∃ C : ℝ, ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J β →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J β →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) := by sorry

/-! ### Theorem 4.1 and Corollary 4.6: upper bounds for the spectral gap -/

/-- **Theorem 4.1 (lower bound on the relaxation time).** The critical coupling is positive, and there is `C` such that
for every `R ≥ 1` the spectral gap of the critical dynamics in the cube `Q_R`, with free boundary and without a field,
is at most `C / R²`.

Inputs: `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`. -/
theorem thm_4_1 {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound) :
    0 < criticalCoupling ∧ ∃ C : ℝ, ∀ R : ℕ, 1 ≤ R → spectralGap (freeMeasure criticalCoupling (cube R)) ≤ C / (R : ℝ) ^ 2 := by sorry

/-- **Corollary 4.6 (periodic boxes).** There is `C` such that for every `L ≥ 1` the spectral gap of the critical
dynamics on `𝕋_L`, without a field, is at most `C / L²`. In `𝕋_2` two bonds join each pair of neighbours. The last
clause is the same bound when one of the two is removed.

Inputs: `PairAverageBound`, `AverageRatioBound`, `PlusBoundaryBound`, and `HuangDecoupling` for `β_c`. -/
theorem cor_4_6 {p q : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
    (hodds : HuangDecoupling criticalCoupling) :
    ∃ C : ℝ, (∀ L : ℕ, 1 ≤ L →
        spectralGap (torusMeasure L (uniform criticalCoupling) fun _ => 0) ≤ C / (L : ℝ) ^ 2) ∧
      spectralGap (torusMeasure 2 (fun x i => if x i = 0 then criticalCoupling else 0) fun _ => 0) ≤ C / 2 ^ 2 := by sorry

/-! ### Theorem 5.1: slightly above the critical coupling -/

/-- **Theorem 5.1 (the ordered side).** Let `ν` be the exponent of the correlation length for `β ↑ β_c`, as in
`DisorderedExponents`. There are `C` and a tolerance `δ₀ > 0` such that for every `0 < δ ≤ δ₀`, with
`N(t) = excessScale δ (β_c + t)`:

* for all small `t > 0` (how small may depend on `δ`) the scale `N(t)` is the least element of a nonempty set, so
  `N(t) ≥ 1`, and for `L ≥ 2` and all couplings in `[0, β_c + t]` the bounds `MixingBounds` hold with the constant
  `C (2 + L)^C exp (C (L / N(t))²)`, for the nonempty subsets of boxes of side `L` and for `𝕋_L` as in Theorem 1.1,
* `N(t) = t^(-ν + o(1))` as `t ↓ 0`.

Inputs: `PairAverageBound`, `AverageRatioBound`, `DisorderedExponents`, `OrderedEstimates`. -/
theorem thm_5_1 {p q ν Δ : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → 1 ≤ excessScale δ (criticalCoupling + t) ∧
        ∀ L : ℕ, 2 ≤ L →
          (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
            ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
              MixingBounds (isingMeasure Λ J h η)
                (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
          ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
            MixingBounds (torusMeasure L J h)
              (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / excessScale δ (criticalCoupling + t)) ^ 2))) ∧
      Tendsto (fun t => Real.log (excessScale δ (criticalCoupling + t)) / Real.log (1 / t)) (𝓝[>] 0) (𝓝 ν) := by sorry

/-- **After Theorem 5.1: polynomial mixing on the ordered side below the crossover.** There is `C` such that for every
`ε > 0`, all large `L` (how large may depend on `ε`) and all `0 < t ≤ L^(-1/ν - ε)` the bounds `MixingBounds` hold with
the constant `L^C` for all couplings in `[0, β_c + t]`, for the nonempty subsets of boxes of side `L` and for `𝕋_L` as
in Theorem 1.1.

Inputs: `PairAverageBound`, `AverageRatioBound`, `DisorderedExponents`, `OrderedEstimates`. -/
theorem thm_5_1_window {p q ν Δ : ℝ} (hpair : PairAverageBound) (hratio : AverageRatioBound p q)
    (hdis : DisorderedExponents ν Δ) (hord : OrderedEstimates ν Δ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ, 0 < t → t ≤ (L : ℝ) ^ (-(1 / ν) - ε) →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J (criticalCoupling + t) →
          MixingBounds (isingMeasure Λ J h η) ((L : ℝ) ^ C)) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J (criticalCoupling + t) →
        MixingBounds (torusMeasure L J h) ((L : ℝ) ^ C) := by sorry

/-! ### Corollary 6.2: the critical dynamics on `ℤ³` -/

/-- **Corollary 6.2 (the critical dynamics on `ℤ³`).** Without a field there is exactly one critical Gibbs measure `μ`,
and with `P_t = latticeDynamics β_c t`:

1. for every continuous `F` the dynamics in the cubes converge to `P_t F`, uniformly in the initial configuration and in
   bounded times, and `P_t F` is continuous. For every `t ≥ 0` and every initial configuration `ξ` there is a law `ν` on
   the configurations, the law of the dynamics at time `t`, with `P_t F(ξ) = ∫ F dν` for all these `F`,
2. `P_0 F = F` and `P_(s+t) F = P_s (P_t F)` for these `F` and `s, t ≥ 0`,
3. if `F` depends only on the spins in a finite set `S`, then `P_t F` has the derivative `P_t (∑_(x ∈ S) (E_x F - F))`
   in `t ≥ 0` (at `t = 0` from the right), where `E_x F` is the mean of `F` when the spin at `x` is drawn from its
   conditional law,
4. `P_t` is reversible for `μ`: `μ[F P_t G] = μ[P_t F G]` for continuous `F`, `G` and `t ≥ 0`,
5. there is an `η > 0` with `FactorizationExponent η`, and for each such `η` there is `C` with the following bounds,
   where `b = p / (2 η)` and `p` is the lower exponent in `AverageRatioBound p q`, `1 < p < q < 3 / 2`. For every finite
   nonempty `S`, every `t ≥ 2`, every function `F` of the spins in `S` with values in `[0, 1]` and every initial
   configuration `ξ`, `|P_t F(ξ) - μ[F]| ≤ C |S| (log t / t)^b`. So the law of the spins in `S` at time `t` has at most
   this total variation distance from `μ`. And for every function `f` of the spins in `S` with `|f| ≤ M`,
   `0 ≤ Cov_μ(f, P_t f) ≤ C M² |S|² (log t / t)^(2b)`.

Inputs: `AverageRatioBound`, `PlusBoundaryBound`, and `HuangDecoupling` for `β_c`. -/
theorem cor_6_2 {p q : ℝ} (hratio : AverageRatioBound p q) (hplus : PlusBoundaryBound)
    (hodds : HuangDecoupling criticalCoupling) :
    ∃ μ : ProbabilityMeasure (Site → Bool), (∀ μ', IsGibbsMeasure criticalCoupling μ' ↔ μ' = μ) ∧
      (∀ F : (Site → Bool) → ℝ, Continuous F →
        (∀ T ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ ξ : Site → Bool,
          |cubeDynamics criticalCoupling n t F ξ - latticeDynamics criticalCoupling t F ξ| ≤ ε) ∧
        (∀ t : ℝ, 0 ≤ t → Continuous (latticeDynamics criticalCoupling t F)) ∧
        latticeDynamics criticalCoupling 0 F = F ∧
        (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → latticeDynamics criticalCoupling (s + t) F =
          latticeDynamics criticalCoupling s (latticeDynamics criticalCoupling t F))) ∧
      (∀ (t : ℝ) (ξ : Site → Bool), 0 ≤ t → ∃ ν : ProbabilityMeasure (Site → Bool), ∀ F : (Site → Bool) → ℝ, Continuous F →
        latticeDynamics criticalCoupling t F ξ = ∫ σ, F σ ∂(ν : Measure (Site → Bool))) ∧
      (∀ (S : Finset Site) (F : (Site → Bool) → ℝ), _root_.DependsOn F (S : Set Site) → ∀ (ξ : Site → Bool) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (fun s => latticeDynamics criticalCoupling s F ξ)
          (latticeDynamics criticalCoupling t (fun σ => ∑ x ∈ S, (kernelMean criticalCoupling {x} F σ - F σ)) ξ)
          (Set.Ici 0) t) ∧
      (∀ F G : (Site → Bool) → ℝ, Continuous F → Continuous G → ∀ t : ℝ, 0 ≤ t →
        ∫ σ, F σ * latticeDynamics criticalCoupling t G σ ∂(μ : Measure (Site → Bool)) =
          ∫ σ, latticeDynamics criticalCoupling t F σ * G σ ∂(μ : Measure (Site → Bool))) ∧
      (∃ η : ℝ, 0 < η ∧ FactorizationExponent η) ∧
      ∀ η : ℝ, 0 < η → FactorizationExponent η → ∃ C : ℝ,
        (∀ (S : Finset Site) (t : ℝ), S.Nonempty → 2 ≤ t → ∀ F : (Site → Bool) → ℝ, _root_.DependsOn F (S : Set Site) →
          (∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) → ∀ ξ : Site → Bool,
            |latticeDynamics criticalCoupling t F ξ - ∫ σ, F σ ∂(μ : Measure (Site → Bool))| ≤
              C * S.card * (Real.log t / t) ^ (p / (2 * η))) ∧
        ∀ (S : Finset Site) (t : ℝ), S.Nonempty → 2 ≤ t → ∀ (f : (Site → Bool) → ℝ) (M : ℝ), _root_.DependsOn f (S : Set Site) →
          (∀ σ, |f σ| ≤ M) →
            0 ≤ ProbabilityTheory.covariance f (latticeDynamics criticalCoupling t f) (μ : Measure (Site → Bool)) ∧
            ProbabilityTheory.covariance f (latticeDynamics criticalCoupling t f) (μ : Measure (Site → Bool)) ≤
              C * M ^ 2 * (S.card : ℝ) ^ 2 * (Real.log t / t) ^ (2 * (p / (2 * η))) := by sorry

end CriticalGlauber
