-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Field

/-!
# Small volumes: a spectral gap bound uniform in the field

For every nonempty finite `Λ ⊆ ℤ³` with `n` sites, all couplings in `[0, β]`, every field `h`
and every boundary condition `η`, the heat-bath Glauber dynamics of the Ising measure
`μ = μ^η_{Λ,J,h}` has spectral gap at least `e^{-12 β (n + 1)}` (`lem_3_4_proof`).

The proof compares `μ` with a product measure `ν`.

* The energy splits as `W + R`, where `W` is the interaction along the edges with both
  endpoints in `Λ` and `R` (boundary edges and field) is an affine function of the spins.
  The product measure `ν` has weights `∝ exp R`.
* There are at most `3n` edges inside `Λ`, so `|W| ≤ 3βn` and `μ / ν` lies in
  `[e^{-6βn}, e^{6βn}]`. Flipping one spin changes `W` by at most `12β` (at most six edges
  meet a site), so the single-site conditional variances satisfy
  `Var^μ_x(f) ≥ e^{-12β} Var^ν_x(f)`.
* For the product measure, the Efron–Stein inequality `Var_ν(f) ≤ ∑_x ν[Var^ν_x(f)]` is proved
  by peeling off one site at a time (law of total variance plus convexity).
* Chaining: `𝓔(f, f) ≥ e^{-12β} μ[∑_x Var^ν_x f] ≥ e^{-12β-6βn} Var_ν(f) ≥ e^{-12β(n+1)} Var_μ(f)`.
-/

@[expose] public section

open Finset

namespace CriticalGlauber

/-! ### Means and variances of probability vectors -/

section Generic

variable {Ω : Type*} [Fintype Ω]

/-- `π[(g - c)²] = π[g²] - 2 c π[g] + c²` for a probability vector `π`. -/
theorem h5_expect_sq_sub (π : Ω → ℝ) (hπ1 : ∑ ω, π ω = 1) (g : Ω → ℝ) (c : ℝ) :
    expect π (fun ω => (g ω - c) ^ 2) =
      expect π (fun ω => g ω ^ 2) - 2 * c * expect π g + c ^ 2 := by
  unfold expect
  have hterm : ∀ ω, π ω * (g ω - c) ^ 2 =
      π ω * g ω ^ 2 - 2 * c * (π ω * g ω) + c ^ 2 * π ω := fun ω => by ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hπ1]
  ring

/-- `Var_π(g) = π[g²] - π[g]²`. -/
theorem h5_variance_eq (π : Ω → ℝ) (hπ1 : ∑ ω, π ω = 1) (g : Ω → ℝ) :
    variance π g = expect π (fun ω => g ω ^ 2) - expect π g ^ 2 := by
  unfold variance
  rw [h5_expect_sq_sub π hπ1]
  ring

/-- `Var_π(g) ≤ π[(g - c)²]` for every constant `c`. -/
theorem h5_variance_le (π : Ω → ℝ) (hπ1 : ∑ ω, π ω = 1) (g : Ω → ℝ) (c : ℝ) :
    variance π g ≤ expect π (fun ω => (g ω - c) ^ 2) := by
  rw [h5_variance_eq π hπ1, h5_expect_sq_sub π hπ1]
  nlinarith [sq_nonneg (expect π g - c)]

theorem h5_variance_nonneg (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) (g : Ω → ℝ) :
    0 ≤ variance π g :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hπ ω) (sq_nonneg _)

theorem h5_expect_mono (π : Ω → ℝ) (hπ : ∀ ω, 0 ≤ π ω) {g g' : Ω → ℝ}
    (hg : ∀ ω, g ω ≤ g' ω) : expect π g ≤ expect π g' :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hg ω) (hπ ω)

/-- If `μ σ ν τ ≤ K μ τ ν σ` for all `σ, τ`, then `μ ≤ K ν`. -/
theorem h5_le_of_cross (μ ν : Ω → ℝ) (hμ1 : ∑ ω, μ ω = 1) (hν1 : ∑ ω, ν ω = 1) (K : ℝ)
    (hK : ∀ σ τ, μ σ * ν τ ≤ K * (μ τ * ν σ)) (σ : Ω) : μ σ ≤ K * ν σ := by
  calc μ σ = ∑ τ, μ σ * ν τ := by rw [← Finset.mul_sum, hν1, mul_one]
    _ ≤ ∑ τ, K * (μ τ * ν σ) := Finset.sum_le_sum fun τ _ => hK σ τ
    _ = K * ν σ := by rw [← Finset.mul_sum, ← Finset.sum_mul, hμ1, one_mul]

/-- If `μ ≤ K ν` pointwise then `Var_μ(f) ≤ K Var_ν(f)`. -/
theorem h5_variance_le_of_le (μ ν : Ω → ℝ) (hμ1 : ∑ ω, μ ω = 1) (K : ℝ)
    (hle : ∀ ω, μ ω ≤ K * ν ω) (f : Ω → ℝ) : variance μ f ≤ K * variance ν f := by
  calc variance μ f ≤ expect μ (fun ω => (f ω - expect ν f) ^ 2) := h5_variance_le μ hμ1 f _
    _ ≤ ∑ ω, K * ν ω * (f ω - expect ν f) ^ 2 :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right (hle ω) (sq_nonneg _)
    _ = K * variance ν f := by
        unfold variance expect
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring

end Generic

/-! ### The Efron–Stein inequality for product measures on `ι → Bool` -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product weight `∏_i q_i(σ_i)`. -/
def h5_prodMeasure (q : ι → Bool → ℝ) (σ : ι → Bool) : ℝ := ∏ i, q i (σ i)

/-- Averaging out the spin at `i`: `q_i(+) g(σ^{i+}) + q_i(-) g(σ^{i-})`. -/
def h5_avg (q : ι → Bool → ℝ) (i : ι) (g : (ι → Bool) → ℝ) (σ : ι → Bool) : ℝ :=
  q i true * g (Function.update σ i true) + q i false * g (Function.update σ i false)

/-- The single-site variance `q_i(+) q_i(-) (g(σ^{i+}) - g(σ^{i-}))²` of the product weight. -/
def h5_siteVar (q : ι → Bool → ℝ) (i : ι) (g : (ι → Bool) → ℝ) (σ : ι → Bool) : ℝ :=
  q i true * q i false * (g (Function.update σ i true) - g (Function.update σ i false)) ^ 2

/-- `g` depends only on the coordinates in `S`. -/
def h5_DepOn (S : Finset ι) (g : (ι → Bool) → ℝ) : Prop :=
  ∀ σ τ : ι → Bool, (∀ i ∈ S, σ i = τ i) → g σ = g τ

variable (q : ι → Bool → ℝ)

theorem h5_prod_update (σ : ι → Bool) (i : ι) (b : Bool) :
    h5_prodMeasure q (Function.update σ i b) = q i b * ∏ k ∈ univ.erase i, q k (σ k) := by
  unfold h5_prodMeasure
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem h5_prodMeasure_eq (σ : ι → Bool) (i : ι) :
    h5_prodMeasure q σ = q i (σ i) * ∏ k ∈ univ.erase i, q k (σ k) := by
  conv_lhs => rw [← Function.update_eq_self i σ]
  exact h5_prod_update q σ i (σ i)

omit [DecidableEq ι] in
theorem h5_prodMeasure_nonneg (hq0 : ∀ i b, 0 ≤ q i b) (σ : ι → Bool) :
    0 ≤ h5_prodMeasure q σ :=
  Finset.prod_nonneg fun i _ => hq0 i (σ i)

theorem h5_prodMeasure_sum (hq1 : ∀ i, q i true + q i false = 1) :
    ∑ σ, h5_prodMeasure q σ = 1 := by
  unfold h5_prodMeasure
  rw [← Fintype.prod_sum]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fintype.sum_bool]
  exact hq1 i

omit [Fintype ι] in
theorem h5_siteVar_nonneg (hq0 : ∀ i b, 0 ≤ q i b) (i : ι) (g : (ι → Bool) → ℝ)
    (σ : ι → Bool) : 0 ≤ h5_siteVar q i g σ :=
  mul_nonneg (mul_nonneg (hq0 i true) (hq0 i false)) (sq_nonneg _)

/-- Averaging out one coordinate does not change the mean: `ν[E_i g] = ν[g]`. -/
theorem h5_expect_avg (hq1 : ∀ i, q i true + q i false = 1) (i : ι) (g : (ι → Bool) → ℝ) :
    expect (h5_prodMeasure q) (h5_avg q i g) = expect (h5_prodMeasure q) g := by
  set ν := h5_prodMeasure q with hνdef
  set A : (ι → Bool) → ℝ := fun σ => ν σ * g σ with hA
  let fl : (ι → Bool) → (ι → Bool) := fun σ => Function.update σ i (!σ i)
  have hfl : Function.Involutive fl := by
    intro σ
    simp [fl]
  have hfli : ∀ σ, fl σ i = !σ i := fun σ => by simp [fl]
  have hpair : ∀ σ, A (Function.update σ i true) + A (Function.update σ i false) =
      A σ + A (fl σ) := by
    intro σ
    cases hσ : σ i
    · have h1 : Function.update σ i false = σ := by
        rw [← hσ]; exact Function.update_eq_self i σ
      have h2 : fl σ = Function.update σ i true := by simp [fl, hσ]
      rw [h1, h2, add_comm]
    · have h1 : Function.update σ i true = σ := by
        rw [← hσ]; exact Function.update_eq_self i σ
      have h2 : fl σ = Function.update σ i false := by simp [fl, hσ]
      rw [h1, h2]
  have hsumfl : ∀ F : (ι → Bool) → ℝ, ∑ σ, F (fl σ) = ∑ σ, F σ :=
    fun F => Equiv.sum_comp (Function.Involutive.toPerm fl hfl) F
  have hqb : ∀ b, q i b + q i (!b) = 1 := by
    intro b; cases b
    · rw [add_comm]; exact hq1 i
    · exact hq1 i
  unfold expect h5_avg
  calc ∑ σ, ν σ * (q i true * g (Function.update σ i true) +
          q i false * g (Function.update σ i false))
      = ∑ σ, q i (σ i) * (A (Function.update σ i true) + A (Function.update σ i false)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [hA, hνdef]
        rw [h5_prodMeasure_eq q σ i, h5_prod_update, h5_prod_update]
        ring
    _ = ∑ σ, q i (σ i) * A σ + ∑ σ, q i (σ i) * A (fl σ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hpair σ]
        ring
    _ = ∑ σ, q i (σ i) * A σ + ∑ σ, q i (!σ i) * A σ := by
        congr 1
        rw [← hsumfl (fun σ => q i (!σ i) * A σ)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hfli σ, Bool.not_not]
    _ = ∑ σ, ν σ * g σ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← add_mul, hqb, one_mul]

omit [Fintype ι] in
/-- Pointwise: `E_i(g²) = (E_i g)² + Var_i(g)`. -/
theorem h5_avg_sq (hq1 : ∀ i, q i true + q i false = 1) (i : ι) (g : (ι → Bool) → ℝ)
    (σ : ι → Bool) :
    h5_avg q i (fun τ => g τ ^ 2) σ = h5_avg q i g σ ^ 2 + h5_siteVar q i g σ := by
  unfold h5_avg h5_siteVar
  have hf : q i false = 1 - q i true := by linarith [hq1 i]
  rw [hf]
  ring

/-- Law of total variance for one coordinate: `Var(g) = ν[Var_i g] + Var(E_i g)`. -/
theorem h5_total_variance (hq1 : ∀ i, q i true + q i false = 1) (i : ι)
    (g : (ι → Bool) → ℝ) :
    variance (h5_prodMeasure q) g =
      expect (h5_prodMeasure q) (h5_siteVar q i g) +
        variance (h5_prodMeasure q) (h5_avg q i g) := by
  have hν1 := h5_prodMeasure_sum q hq1
  rw [h5_variance_eq _ hν1 g, h5_variance_eq _ hν1 (h5_avg q i g), h5_expect_avg q hq1 i g,
    ← h5_expect_avg q hq1 i (fun τ => g τ ^ 2)]
  have hsplit : expect (h5_prodMeasure q) (h5_avg q i fun τ => g τ ^ 2) =
      expect (h5_prodMeasure q) (fun σ => h5_avg q i g σ ^ 2) +
        expect (h5_prodMeasure q) (h5_siteVar q i g) := by
    unfold expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [h5_avg_sq q hq1 i g σ]
    ring
  rw [hsplit]
  ring

/-- `(p A + r B)² ≤ p A² + r B²` for weights `p, r ≥ 0` with `p + r = 1`. -/
theorem h5_convex_sq (p r A B : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hpr : p + r = 1) :
    (p * A + r * B) ^ 2 ≤ p * A ^ 2 + r * B ^ 2 := by
  have hr' : r = 1 - p := by linarith
  subst hr'
  nlinarith [mul_nonneg (mul_nonneg hp hr) (sq_nonneg (A - B))]

omit [Fintype ι] in
/-- Convexity: for `j ≠ i`, `Var_j(E_i g) ≤ E_i(Var_j g)` pointwise. -/
theorem h5_siteVar_avg_le (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, q i true + q i false = 1)
    {i j : ι} (hji : j ≠ i) (g : (ι → Bool) → ℝ) (σ : ι → Bool) :
    h5_siteVar q j (h5_avg q i g) σ ≤ h5_avg q i (h5_siteVar q j g) σ := by
  unfold h5_siteVar h5_avg
  simp only [Function.update_comm hji]
  have hx := h5_convex_sq (q i true) (q i false)
    (g (Function.update (Function.update σ i true) j true) -
      g (Function.update (Function.update σ i true) j false))
    (g (Function.update (Function.update σ i false) j true) -
      g (Function.update (Function.update σ i false) j false))
    (hq0 i true) (hq0 i false) (hq1 i)
  have hjj := mul_nonneg (hq0 j true) (hq0 j false)
  calc _ = q j true * q j false *
        (q i true * (g (Function.update (Function.update σ i true) j true) -
          g (Function.update (Function.update σ i true) j false)) +
         q i false * (g (Function.update (Function.update σ i false) j true) -
          g (Function.update (Function.update σ i false) j false))) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hjj
    _ = _ := by ring

omit [Fintype ι] in
theorem h5_depOn_avg {S : Finset ι} {a : ι} {g : (ι → Bool) → ℝ}
    (hg : h5_DepOn (insert a S) g) : h5_DepOn S (h5_avg q a g) := by
  intro σ τ hστ
  have key : ∀ b, g (Function.update σ a b) = g (Function.update τ a b) := by
    intro b
    apply hg
    intro k hk
    by_cases hka : k = a
    · subst hka
      simp
    · rw [Function.update_of_ne hka, Function.update_of_ne hka]
      exact hστ k ((Finset.mem_insert.mp hk).resolve_left hka)
  unfold h5_avg
  rw [key, key]

theorem h5_efron_stein_aux (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, q i true + q i false = 1)
    (S : Finset ι) : ∀ g : (ι → Bool) → ℝ, h5_DepOn S g →
      variance (h5_prodMeasure q) g ≤ ∑ i ∈ S, expect (h5_prodMeasure q) (h5_siteVar q i g) := by
  have hν0 := h5_prodMeasure_nonneg q hq0
  have hν1 := h5_prodMeasure_sum q hq1
  induction S using Finset.induction_on with
  | empty =>
    intro g hg
    have hconst : ∀ σ τ, g σ = g τ := fun σ τ => hg σ τ (by simp)
    have hE : ∀ σ, expect (h5_prodMeasure q) g = g σ := by
      intro σ
      unfold expect
      calc ∑ τ, h5_prodMeasure q τ * g τ = ∑ τ, h5_prodMeasure q τ * g σ :=
            Finset.sum_congr rfl fun τ _ => by rw [hconst τ σ]
        _ = g σ := by rw [← Finset.sum_mul, hν1, one_mul]
    have h0 : ∀ σ, (g σ - expect (h5_prodMeasure q) g) ^ 2 = 0 := fun σ => by
      rw [hE σ, sub_self]; ring
    have hv : variance (h5_prodMeasure q) g = 0 := by
      unfold variance
      simp only [h0]
      simp [expect]
    rw [hv, Finset.sum_empty]
  | @insert a S haS ih =>
    intro g hg
    rw [h5_total_variance q hq1 a g, Finset.sum_insert haS]
    have h1 := ih (h5_avg q a g) (h5_depOn_avg q hg)
    have h2 : ∑ i ∈ S, expect (h5_prodMeasure q) (h5_siteVar q i (h5_avg q a g)) ≤
        ∑ i ∈ S, expect (h5_prodMeasure q) (h5_siteVar q i g) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hja : j ≠ a := fun hja => haS (hja ▸ hj)
      calc expect (h5_prodMeasure q) (h5_siteVar q j (h5_avg q a g))
          ≤ expect (h5_prodMeasure q) (h5_avg q a (h5_siteVar q j g)) :=
            h5_expect_mono _ hν0 fun σ => h5_siteVar_avg_le q hq0 hq1 hja g σ
        _ = expect (h5_prodMeasure q) (h5_siteVar q j g) := h5_expect_avg q hq1 a _
    linarith

/-- **Efron–Stein inequality** for the product weight: `Var_ν(g) ≤ ∑_i ν[Var_i(g)]`. -/
theorem h5_efron_stein (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, q i true + q i false = 1)
    (g : (ι → Bool) → ℝ) :
    variance (h5_prodMeasure q) g ≤ ∑ i, expect (h5_prodMeasure q) (h5_siteVar q i g) :=
  h5_efron_stein_aux q hq0 hq1 univ g
    fun _ _ hστ => congrArg g (funext fun i => hστ i (mem_univ i))

end Product

/-! ### Single-site conditional laws on `Config Λ` -/

section Single

variable {Λ : Finset Site}

theorem h5_update_ne (j : Λ) (σ : Config Λ) :
    Function.update σ j true ≠ Function.update σ j false := by
  intro hc
  have := congrFun hc j
  simp at this

theorem h5_mem_fiber_single (j : Λ) (σ τ : Config Λ) :
    τ ∈ fiber {(j : Site)} σ ↔
      τ = Function.update σ j true ∨ τ = Function.update σ j false := by
  simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hτ
    have hτ' : τ = Function.update σ j (τ j) := by
      funext y
      by_cases hy : y = j
      · subst hy
        simp
      · rw [Function.update_of_ne hy]
        exact hτ y fun hc => hy (Subtype.ext hc)
    cases hb : τ j
    · rw [hb] at hτ'
      exact Or.inr hτ'
    · rw [hb] at hτ'
      exact Or.inl hτ'
  · rintro (rfl | rfl) y hy <;>
      exact Function.update_of_ne (fun hc => hy (congrArg Subtype.val hc)) _ _

/-- The mean under the single-site conditional law at `j`. -/
theorem h5_expect_condMeasure_single (μ : Config Λ → ℝ) (j : Λ) (σ : Config Λ)
    (g : Config Λ → ℝ) :
    expect (condMeasure μ {(j : Site)} σ) g =
      (μ (Function.update σ j true) * g (Function.update σ j true) +
        μ (Function.update σ j false) * g (Function.update σ j false)) /
        (μ (Function.update σ j true) + μ (Function.update σ j false)) := by
  have hfib : fiber {(j : Site)} σ =
      {Function.update σ j true, Function.update σ j false} := by
    ext τ
    rw [h5_mem_fiber_single]
    simp
  unfold expect condMeasure
  rw [hfib, Finset.sum_pair (h5_update_ne j σ)]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair (h5_update_ne j σ)]
  ring

/-- The single-site conditional variance is the two-point variance
`a b / (a + b)² (f(σ^{j+}) - f(σ^{j-}))²` with `a = μ(σ^{j+})`, `b = μ(σ^{j-})`. -/
theorem h5_condVar_single (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (j : Λ) (σ : Config Λ)
    (f : Config Λ → ℝ) :
    condVar μ {(j : Site)} f σ =
      μ (Function.update σ j true) * μ (Function.update σ j false) /
        (μ (Function.update σ j true) + μ (Function.update σ j false)) ^ 2 *
        (f (Function.update σ j true) - f (Function.update σ j false)) ^ 2 := by
  unfold condVar variance
  rw [h5_expect_condMeasure_single, h5_expect_condMeasure_single]
  have ha := hμ (Function.update σ j true)
  have hb := hμ (Function.update σ j false)
  field_simp
  ring

/-- Two-point comparison: if `a/b` and `p/r` differ by a factor in `[e^{-D}, e^D]`, then
`a b / (a + b)² ≥ e^{-D} p r` (with `p + r = 1`). -/
theorem h5_two_point (a b p r D : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + r = 1) (hD : 0 ≤ D) (h1 : a * r ≤ Real.exp D * (b * p))
    (h2 : b * p ≤ Real.exp D * (a * r)) :
    Real.exp (-D) * (p * r) ≤ a * b / (a + b) ^ 2 := by
  have hE : 1 ≤ Real.exp D := Real.one_le_exp hD
  have i1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg ha.le hp)
  have i2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hb.le hr)
  have i3 : p * r * a * b ≤ Real.exp D * (p * r * a * b) :=
    le_mul_of_one_le_left (by positivity) hE
  have key : p * r * (a + b) ^ 2 ≤ Real.exp D * (a * b) := by
    calc p * r * (a + b) ^ 2 = a * r * (a * p) + 2 * (p * r * a * b) + b * p * (b * r) := by
          ring
      _ ≤ Real.exp D * (b * p) * (a * p) + 2 * (Real.exp D * (p * r * a * b)) +
            Real.exp D * (a * r) * (b * r) := by linarith
      _ = Real.exp D * (a * b) * (p + r) ^ 2 := by ring
      _ = Real.exp D * (a * b) := by rw [hpr]; ring
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp (-D) * (p * r) * (a + b) ^ 2 = Real.exp (-D) * (p * r * (a + b) ^ 2) := by ring
    _ ≤ Real.exp (-D) * (Real.exp D * (a * b)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = a * b := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Comparison of single-site conditional variances: `Var^μ_j(f) ≥ e^{-D} Var^ν_j(f)`. -/
theorem h5_condVar_ge (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (q : Λ → Bool → ℝ)
    (hq0 : ∀ i b, 0 ≤ q i b) (hq1 : ∀ i, q i true + q i false = 1) (D : ℝ) (hD : 0 ≤ D)
    (j : Λ) (σ : Config Λ) (f : Config Λ → ℝ)
    (h1 : μ (Function.update σ j true) * q j false ≤
      Real.exp D * (μ (Function.update σ j false) * q j true))
    (h2 : μ (Function.update σ j false) * q j true ≤
      Real.exp D * (μ (Function.update σ j true) * q j false)) :
    Real.exp (-D) * h5_siteVar q j f σ ≤ condVar μ {(j : Site)} f σ := by
  rw [h5_condVar_single μ hμ, h5_siteVar]
  have hab := h5_two_point _ _ _ _ D (hμ _) (hμ _) (hq0 j true) (hq0 j false) (hq1 j) hD h1 h2
  calc Real.exp (-D) * (q j true * q j false *
        (f (Function.update σ j true) - f (Function.update σ j false)) ^ 2)
      = Real.exp (-D) * (q j true * q j false) *
        (f (Function.update σ j true) - f (Function.update σ j false)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (sq_nonneg _)

/-- A cross-ratio bound between two configurations that differ at `j` only, transferred from the
product weight to its single-site factor. -/
theorem h5_flip_cross (μ : Config Λ → ℝ) (q : Λ → Bool → ℝ) (hq : ∀ i b, 0 < q i b) (K : ℝ)
    (j : Λ) (σ : Config Λ) (b b' : Bool)
    (hK : μ (Function.update σ j b) * h5_prodMeasure q (Function.update σ j b') ≤
      K * (μ (Function.update σ j b') * h5_prodMeasure q (Function.update σ j b))) :
    μ (Function.update σ j b) * q j b' ≤ K * (μ (Function.update σ j b') * q j b) := by
  rw [h5_prod_update, h5_prod_update] at hK
  set R := ∏ k ∈ univ.erase j, q k (σ k) with hRdef
  have hR : 0 < R := Finset.prod_pos fun k _ => hq k (σ k)
  refine le_of_mul_le_mul_right ?_ hR
  calc μ (Function.update σ j b) * q j b' * R = μ (Function.update σ j b) * (q j b' * R) := by
        ring
    _ ≤ K * (μ (Function.update σ j b') * (q j b * R)) := hK
    _ = K * (μ (Function.update σ j b') * q j b) * R := by ring

/-- For `Λ` nonempty and `μ > 0`, some `f` has nonzero variance (an indicator). -/
theorem h5_exists_var_ne (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (hne : Λ.Nonempty) : Nonempty {f : Config Λ → ℝ // variance μ f ≠ 0} := by
  obtain ⟨x, hx⟩ := hne
  let j : Λ := ⟨x, hx⟩
  let σ0 : Config Λ := fun _ => true
  have h01 : Function.update σ0 j false ≠ σ0 := by
    intro hc
    have := congrFun hc j
    simp [σ0] at this
  have hlt : μ σ0 < 1 := by
    have hle : μ (Function.update σ0 j false) + μ σ0 ≤ ∑ σ, μ σ := by
      rw [← Finset.sum_pair h01]
      exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ => (hμ σ).le
    linarith [hμ (Function.update σ0 j false)]
  refine ⟨⟨fun σ => if σ = σ0 then 1 else 0, ne_of_gt ?_⟩⟩
  have hm : expect μ (fun σ => if σ = σ0 then (1 : ℝ) else 0) = μ σ0 := by
    unfold expect
    simp
  unfold variance
  rw [hm]
  show 0 < ∑ σ, μ σ * ((if σ = σ0 then (1 : ℝ) else 0) - μ σ0) ^ 2
  calc (0 : ℝ) < μ σ0 * ((if σ0 = σ0 then (1 : ℝ) else 0) - μ σ0) ^ 2 := by
        rw [ite_eq_left rfl]
        exact mul_pos (hμ σ0) (pow_pos (by linarith) 2)
    _ ≤ ∑ σ, μ σ * ((if σ = σ0 then (1 : ℝ) else 0) - μ σ0) ^ 2 :=
        Finset.single_le_sum (f := fun σ => μ σ * ((if σ = σ0 then (1 : ℝ) else 0) - μ σ0) ^ 2)
          (fun σ _ => mul_nonneg (hμ σ).le (sq_nonneg _)) (mem_univ σ0)

end Single

/-! ### Affine functions of the spins -/

section Affine

variable {Λ : Finset Site}

/-- `F σ = C + ∑_y c_y σ_y`: an affine function of the spins. -/
def h5_IsAffine (F : Config Λ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ c : Λ → ℝ, ∀ σ, F σ = C + ∑ y, c y * spin (σ y)

theorem h5_isAffine_of_eq {F G : Config Λ → ℝ} (hFG : ∀ σ, F σ = G σ) (hG : h5_IsAffine G) :
    h5_IsAffine F := by
  obtain ⟨C, c, hc⟩ := hG
  exact ⟨C, c, fun σ => (hFG σ).trans (hc σ)⟩

theorem h5_isAffine_add {F G : Config Λ → ℝ} (hF : h5_IsAffine F) (hG : h5_IsAffine G) :
    h5_IsAffine (fun σ => F σ + G σ) := by
  obtain ⟨C, c, hc⟩ := hF
  obtain ⟨D, d, hd⟩ := hG
  refine ⟨C + D, fun y => c y + d y, fun σ => ?_⟩
  simp only [hc, hd, add_mul, Finset.sum_add_distrib]
  ring

theorem h5_isAffine_mul {F : Config Λ → ℝ} (a : ℝ) (hF : h5_IsAffine F) :
    h5_IsAffine (fun σ => a * F σ) := by
  obtain ⟨C, c, hc⟩ := hF
  refine ⟨a * C, fun y => a * c y, fun σ => ?_⟩
  simp only [hc, mul_add, Finset.mul_sum, mul_assoc]

theorem h5_isAffine_sum {α : Type*} (s : Finset α) (F : α → Config Λ → ℝ)
    (hF : ∀ k ∈ s, h5_IsAffine (F k)) : h5_IsAffine (fun σ => ∑ k ∈ s, F k σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, fun σ => by simp⟩
  | @insert a s ha ih =>
    refine h5_isAffine_of_eq (fun σ => Finset.sum_insert ha) ?_
    exact h5_isAffine_add (hF a (mem_insert_self a s))
      (ih fun k hk => hF k (mem_insert_of_mem hk))

theorem h5_isAffine_site (η : Site → Bool) (z : Site) :
    h5_IsAffine (fun σ : Config Λ => spin (extend σ η z)) := by
  by_cases hz : z ∈ Λ
  · refine ⟨0, fun y => if y = ⟨z, hz⟩ then 1 else 0, fun σ => ?_⟩
    simp [extend, hz]
  · refine ⟨spin (η z), fun _ => 0, fun σ => ?_⟩
    simp [extend, hz]

theorem h5_extend_not_mem (σ : Config Λ) (η : Site → Bool) {z : Site} (hz : z ∉ Λ) :
    extend σ η z = η z :=
  dite_eq_right hz

theorem h5_extend_update_ne (η : Site → Bool) (j : Λ) (σ : Config Λ) (b : Bool) {w : Site}
    (hw : w ≠ j) : extend (Function.update σ j b) η w = extend σ η w := by
  unfold extend
  split_ifs with hwΛ
  · exact Function.update_of_ne (fun hc => hw (congrArg Subtype.val hc)) _ _
  · rfl

end Affine

/-! ### The Ising energy: inner interaction plus an affine part -/

section Ising

variable (Λ : Finset Site) (J : Couplings) (h : Site → ℝ) (η : Site → Bool)

/-- The interaction along the edges with both endpoints in `Λ`. -/
noncomputable def h5_inner (σ : Config Λ) : ℝ :=
  ∑ i : Fin 3, ∑ x ∈ (edgeBases Λ i).filter (fun x => x ∈ Λ ∧ x + unitVec i ∈ Λ),
    J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))

/-- The rest of the energy: the boundary edges and the field. -/
noncomputable def h5_outer (σ : Config Λ) : ℝ :=
  (∑ i : Fin 3, ∑ x ∈ (edgeBases Λ i).filter (fun x => ¬(x ∈ Λ ∧ x + unitVec i ∈ Λ)),
    J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))) +
  ∑ x ∈ Λ, h x * spin (extend σ η x)

theorem h5_energy_split (σ : Config Λ) :
    isingEnergy Λ J h η σ = h5_inner Λ J η σ + h5_outer Λ J h η σ := by
  unfold isingEnergy h5_inner h5_outer
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter_add_sum_filter_not]

theorem h5_outer_affine : h5_IsAffine (fun σ => h5_outer Λ J h η σ) := by
  unfold h5_outer
  apply h5_isAffine_add
  · apply h5_isAffine_sum
    intro i _
    apply h5_isAffine_sum
    intro x hx
    rw [Finset.mem_filter] at hx
    by_cases hxΛ : x ∈ Λ
    · have hx' : x + unitVec i ∉ Λ := fun hc => hx.2 ⟨hxΛ, hc⟩
      refine h5_isAffine_of_eq (fun σ => ?_)
        (h5_isAffine_mul (J x i * spin (η (x + unitVec i))) (h5_isAffine_site η x))
      simp only [h5_extend_not_mem σ η hx']
      ring
    · refine h5_isAffine_of_eq (fun σ => ?_)
        (h5_isAffine_mul (J x i * spin (η x)) (h5_isAffine_site η (x + unitVec i)))
      simp only [h5_extend_not_mem σ η hxΛ]
  · apply h5_isAffine_sum
    intro x _
    exact h5_isAffine_mul (h x) (h5_isAffine_site η x)

theorem h5_abs_spin (b : Bool) : |spin b| = 1 := by
  cases b <;> simp [spin]

theorem h5_abs_term (β : ℝ) (hJ : CouplingsBetween J β) (x : Site) (i : Fin 3) (u v : Bool) :
    |J x i * spin u * spin v| = J x i := by
  rw [abs_mul, abs_mul, h5_abs_spin, h5_abs_spin, mul_one, mul_one, abs_of_nonneg (hJ x i).1]

/-- At most `3n` edges lie inside `Λ`, so `|W| ≤ 3 β n`. -/
theorem h5_inner_abs_le (β : ℝ) (hJ : CouplingsBetween J β) (σ : Config Λ) :
    |h5_inner Λ J η σ| ≤ 3 * β * Λ.card := by
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  unfold h5_inner
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin 3, |∑ x ∈ (edgeBases Λ i).filter (fun x => x ∈ Λ ∧ x + unitVec i ∈ Λ),
        J x i * spin (extend σ η x) * spin (extend σ η (x + unitVec i))|
      ≤ ∑ i : Fin 3, (((edgeBases Λ i).filter
          (fun x => x ∈ Λ ∧ x + unitVec i ∈ Λ)).card : ℝ) * β := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ x ∈ (edgeBases Λ i).filter (fun x => x ∈ Λ ∧ x + unitVec i ∈ Λ), β :=
              Finset.sum_le_sum fun x _ => by
                rw [h5_abs_term J β hJ x i]
                exact (hJ x i).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i : Fin 3, (Λ.card : ℝ) * β := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ hβ
        exact_mod_cast Finset.card_le_card fun x (hx : x ∈ (edgeBases Λ i).filter
          (fun x => x ∈ Λ ∧ x + unitVec i ∈ Λ)) => (Finset.mem_filter.mp hx).2.1
    _ = 3 * β * Λ.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Flipping one spin changes a single edge term only if the edge meets that site. -/
theorem h5_term_flip (β : ℝ) (hJ : CouplingsBetween J β) (j : Λ) (σ : Config Λ)
    (b b' : Bool) (x : Site) (i : Fin 3) :
    |J x i * spin (extend (Function.update σ j b) η x) *
          spin (extend (Function.update σ j b) η (x + unitVec i)) -
        J x i * spin (extend (Function.update σ j b') η x) *
          spin (extend (Function.update σ j b') η (x + unitVec i))| ≤
      (if x = (j : Site) then 2 * β else 0) +
        (if x + unitVec i = (j : Site) then 2 * β else 0) := by
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  have a1 := abs_le.mp (le_of_eq (h5_abs_term J β hJ x i
    (extend (Function.update σ j b) η x) (extend (Function.update σ j b) η (x + unitVec i))))
  have a2 := abs_le.mp (le_of_eq (h5_abs_term J β hJ x i
    (extend (Function.update σ j b') η x) (extend (Function.update σ j b') η (x + unitVec i))))
  have hJb := (hJ x i).2
  by_cases h1 : x = (j : Site)
  · rw [ite_eq_left h1]
    have h0 : 0 ≤ (if x + unitVec i = (j : Site) then 2 * β else 0) := by
      split_ifs <;> linarith
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · by_cases h2 : x + unitVec i = (j : Site)
    · rw [ite_eq_left h2, ite_eq_right h1, abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · rw [ite_eq_right h1, ite_eq_right h2, h5_extend_update_ne η j σ b h1,
        h5_extend_update_ne η j σ b' h1, h5_extend_update_ne η j σ b h2,
        h5_extend_update_ne η j σ b' h2, sub_self, abs_zero]
      norm_num

/-- Flipping one spin changes `W` by at most `12 β` (six edges meet a site). -/
theorem h5_inner_flip (β : ℝ) (hJ : CouplingsBetween J β) (j : Λ) (σ : Config Λ)
    (b b' : Bool) :
    h5_inner Λ J η (Function.update σ j b) - h5_inner Λ J η (Function.update σ j b') ≤
      12 * β := by
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  unfold h5_inner
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _i : Fin 3, (2 * β + 2 * β) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.sum_le_sum fun x _ => le_abs_self _).trans ?_
        refine (Finset.sum_le_sum fun x _ => h5_term_flip Λ J η β hJ j σ b b' x i).trans ?_
        rw [Finset.sum_add_distrib]
        have hshift : ∀ x : Site, (if x + unitVec i = (j : Site) then 2 * β else 0) =
            (if x = (j : Site) - unitVec i then 2 * β else 0) := by
          intro x
          simp only [eq_sub_iff_add_eq]
        simp only [hshift, Finset.sum_ite_eq']
        split_ifs <;> linarith
    _ = 12 * β := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The single-site weights of the comparison product measure. -/
noncomputable def h5_q (c : Λ → ℝ) (y : Λ) (b : Bool) : ℝ :=
  Real.exp (c y * spin b) / (Real.exp (c y * spin true) + Real.exp (c y * spin false))

theorem h5_q_pos (c : Λ → ℝ) (y : Λ) (b : Bool) : 0 < h5_q Λ c y b :=
  div_pos (Real.exp_pos _) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem h5_q_sum (c : Λ → ℝ) (y : Λ) : h5_q Λ c y true + h5_q Λ c y false = 1 := by
  unfold h5_q
  rw [← add_div, div_self (ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _)))]

theorem h5_prodMeasure_q (c : Λ → ℝ) (σ : Config Λ) :
    h5_prodMeasure (h5_q Λ c) σ = Real.exp (∑ y, c y * spin (σ y)) /
      ∏ y, (Real.exp (c y * spin true) + Real.exp (c y * spin false)) := by
  unfold h5_prodMeasure h5_q
  rw [Finset.prod_div_distrib, Real.exp_sum]

theorem h5_ratio_aux (Eσ Eτ Wσ Wτ Lσ Lτ C Z Z' : ℝ) (hσ : Eσ = Wσ + (C + Lσ))
    (hτ : Eτ = Wτ + (C + Lτ)) :
    Real.exp Eσ / Z * (Real.exp Lτ / Z') =
      Real.exp (Wσ - Wτ) * (Real.exp Eτ / Z * (Real.exp Lσ / Z')) := by
  have h1 : Real.exp Eσ * Real.exp Lτ = Real.exp (Wσ - Wτ) * (Real.exp Eτ * Real.exp Lσ) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hσ, hτ]
    congr 1
    ring
  calc Real.exp Eσ / Z * (Real.exp Lτ / Z') = (Real.exp Eσ * Real.exp Lτ) / (Z * Z') := by ring
    _ = (Real.exp (Wσ - Wτ) * (Real.exp Eτ * Real.exp Lσ)) / (Z * Z') := by rw [h1]
    _ = _ := by ring

/-- `μ(σ) ν(τ) = e^{W(σ) - W(τ)} μ(τ) ν(σ)`. -/
theorem h5_ratio (C : ℝ) (c : Λ → ℝ)
    (hC : ∀ σ, h5_outer Λ J h η σ = C + ∑ y, c y * spin (σ y)) (σ τ : Config Λ) :
    isingMeasure Λ J h η σ * h5_prodMeasure (h5_q Λ c) τ =
      Real.exp (h5_inner Λ J η σ - h5_inner Λ J η τ) *
        (isingMeasure Λ J h η τ * h5_prodMeasure (h5_q Λ c) σ) := by
  unfold isingMeasure isingWeight
  rw [h5_prodMeasure_q, h5_prodMeasure_q]
  exact h5_ratio_aux _ _ _ _ _ _ C _ _ (by rw [h5_energy_split, hC]) (by rw [h5_energy_split, hC])

theorem h5_ising_pos (σ : Config Λ) : 0 < isingMeasure Λ J h η σ :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem h5_ising_sum : ∑ σ, isingMeasure Λ J h η σ = 1 := by
  have hZ : 0 < ∑ τ, isingWeight Λ J h η τ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  unfold isingMeasure
  rw [← Finset.sum_div, div_self (ne_of_gt hZ)]

end Ising

/-! ### The main bound -/

/-- **Small volumes, uniformly in the field.** For every nonempty finite `Λ`, all couplings in
`[0, β]`, every field and every boundary condition, `gap(μ) ≥ e^{-12 β (|Λ| + 1)}`. -/
theorem lem_3_4_proof (β : ℝ) (Λ : Finset Site) (hne : Λ.Nonempty) (J : Couplings)
    (hJ : CouplingsBetween J β) (h : Site → ℝ) (η : Site → Bool) :
    Real.exp (-12 * β * ((Λ.card : ℝ) + 1)) ≤ spectralGap (isingMeasure Λ J h η) := by
  have hβ : 0 ≤ β := (hJ 0 0).1.trans (hJ 0 0).2
  obtain ⟨C, c, hC⟩ := h5_outer_affine Λ J h η
  have hμ0 : ∀ σ, 0 < isingMeasure Λ J h η σ := h5_ising_pos Λ J h η
  have hμ1 : ∑ σ, isingMeasure Λ J h η σ = 1 := h5_ising_sum Λ J h η
  have hq0 : ∀ y b, 0 ≤ h5_q Λ c y b := fun y b => (h5_q_pos Λ c y b).le
  have hq1 : ∀ y, h5_q Λ c y true + h5_q Λ c y false = 1 := h5_q_sum Λ c
  have hν0 : ∀ σ, 0 ≤ h5_prodMeasure (h5_q Λ c) σ := h5_prodMeasure_nonneg _ hq0
  have hν1 : ∑ σ, h5_prodMeasure (h5_q Λ c) σ = 1 := h5_prodMeasure_sum _ hq1
  have hosc : ∀ σ τ, h5_inner Λ J η σ - h5_inner Λ J η τ ≤ 6 * β * Λ.card := by
    intro σ τ
    have a1 := abs_le.mp (h5_inner_abs_le Λ J η β hJ σ)
    have a2 := abs_le.mp (h5_inner_abs_le Λ J η β hJ τ)
    linarith [a1.1, a1.2, a2.1, a2.2]
  have hcross : ∀ σ τ, isingMeasure Λ J h η σ * h5_prodMeasure (h5_q Λ c) τ ≤
      Real.exp (6 * β * Λ.card) *
        (isingMeasure Λ J h η τ * h5_prodMeasure (h5_q Λ c) σ) := fun σ τ =>
    (h5_ratio Λ J h η C c hC σ τ).trans_le (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (hosc σ τ)) (mul_nonneg (hμ0 τ).le (hν0 σ)))
  have hμν := h5_le_of_cross _ _ hμ1 hν1 _ hcross
  have hνμ := h5_le_of_cross _ _ hν1 hμ1 _ fun σ τ => by
    rw [mul_comm (h5_prodMeasure (h5_q Λ c) σ), mul_comm (h5_prodMeasure (h5_q Λ c) τ)]
    exact hcross τ σ
  have hloc : ∀ (j : Λ) (σ : Config Λ) (f : Config Λ → ℝ),
      Real.exp (-(12 * β)) * h5_siteVar (h5_q Λ c) j f σ ≤
        condVar (isingMeasure Λ J h η) {(j : Site)} f σ := by
    intro j σ f
    have hfl : ∀ b b', isingMeasure Λ J h η (Function.update σ j b) * h5_q Λ c j b' ≤
        Real.exp (12 * β) * (isingMeasure Λ J h η (Function.update σ j b') * h5_q Λ c j b) := by
      intro b b'
      refine h5_flip_cross _ _ (h5_q_pos Λ c) _ j σ b b' ?_
      exact (h5_ratio Λ J h η C c hC _ _).trans_le (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (h5_inner_flip Λ J η β hJ j σ b b'))
        (mul_nonneg (hμ0 _).le (hν0 _)))
    exact h5_condVar_ge _ hμ0 _ hq0 hq1 (12 * β) (by linarith) j σ f (hfl true false)
      (hfl false true)
  have hmain : ∀ f : Config Λ → ℝ, Real.exp (-12 * β * ((Λ.card : ℝ) + 1)) *
      variance (isingMeasure Λ J h η) f ≤ dirichletForm (isingMeasure Λ J h η) f := by
    intro f
    have hES := h5_efron_stein (h5_q Λ c) hq0 hq1 f
    have hvar := h5_variance_le_of_le _ _ hμ1 _ hμν f
    have hterm : ∀ j : Λ, Real.exp (-(12 * β)) * Real.exp (-(6 * β * Λ.card)) *
        expect (h5_prodMeasure (h5_q Λ c)) (h5_siteVar (h5_q Λ c) j f) ≤
          expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) {(j : Site)} f) := by
      intro j
      unfold expect
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have h2 : Real.exp (-(6 * β * Λ.card)) * h5_prodMeasure (h5_q Λ c) σ ≤
          isingMeasure Λ J h η σ := by
        have hh := mul_le_mul_of_nonneg_left (hνμ σ) (Real.exp_pos (-(6 * β * Λ.card))).le
        rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
      have hs := h5_siteVar_nonneg (h5_q Λ c) hq0 j f σ
      calc Real.exp (-(12 * β)) * Real.exp (-(6 * β * Λ.card)) *
            (h5_prodMeasure (h5_q Λ c) σ * h5_siteVar (h5_q Λ c) j f σ)
          = (Real.exp (-(6 * β * Λ.card)) * h5_prodMeasure (h5_q Λ c) σ) *
              (Real.exp (-(12 * β)) * h5_siteVar (h5_q Λ c) j f σ) := by ring
        _ ≤ isingMeasure Λ J h η σ * (Real.exp (-(12 * β)) * h5_siteVar (h5_q Λ c) j f σ) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (Real.exp_pos _).le hs)
        _ ≤ isingMeasure Λ J h η σ * condVar (isingMeasure Λ J h η) {(j : Site)} f σ :=
            mul_le_mul_of_nonneg_left (hloc j σ f) (hμ0 σ).le
    calc Real.exp (-12 * β * ((Λ.card : ℝ) + 1)) * variance (isingMeasure Λ J h η) f
        ≤ Real.exp (-12 * β * ((Λ.card : ℝ) + 1)) *
            (Real.exp (6 * β * Λ.card) * variance (h5_prodMeasure (h5_q Λ c)) f) :=
          mul_le_mul_of_nonneg_left hvar (Real.exp_pos _).le
      _ = Real.exp (-(12 * β)) * Real.exp (-(6 * β * Λ.card)) *
            variance (h5_prodMeasure (h5_q Λ c)) f := by
          rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (-(12 * β)) * Real.exp (-(6 * β * Λ.card)) *
            ∑ j : Λ, expect (h5_prodMeasure (h5_q Λ c)) (h5_siteVar (h5_q Λ c) j f) :=
          mul_le_mul_of_nonneg_left hES (by positivity)
      _ = ∑ j : Λ, Real.exp (-(12 * β)) * Real.exp (-(6 * β * Λ.card)) *
            expect (h5_prodMeasure (h5_q Λ c)) (h5_siteVar (h5_q Λ c) j f) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : Λ, expect (isingMeasure Λ J h η)
            (condVar (isingMeasure Λ J h η) {(j : Site)} f) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = dirichletForm (isingMeasure Λ J h η) f :=
          Finset.sum_coe_sort Λ fun x =>
            expect (isingMeasure Λ J h η) (condVar (isingMeasure Λ J h η) {x} f)
  unfold spectralGap
  have := h5_exists_var_ne _ hμ0 hμ1 hne
  refine le_ciInf fun f => ?_
  have hpos : 0 < variance (isingMeasure Λ J h η) f.1 :=
    lt_of_le_of_ne (h5_variance_nonneg _ (fun σ => (hμ0 σ).le) f.1) (Ne.symm f.2)
  rw [le_div_iff₀ hpos]
  exact hmain f.1

end CriticalGlauber
