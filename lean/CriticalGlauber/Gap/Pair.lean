-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Upper
public import CriticalGlauber.Mix.Region
public import CriticalGlauber.Torus.Law

/-!
# The spectral gap and the spins in two distant cubes

A law without a field is invariant under the reversal of all spins.  Let `U` and `V` be the sums of the spins in two cubes of side `m` at
distance of the order `m`.  If the pair correlations between the cubes are at least `c a`, and the second moments of `U` and `V` are at
most `C a m⁶`, the bound of `gap_upper` gives a gap of at most a constant times `m⁻²`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

/-! ### Spin reversal -/

/-- The law does not change if all spins are reversed. -/
def FlipInvariant (μ : Config Λ → ℝ) : Prop := ∀ σ : Config Λ, (μ fun x => !σ x) = μ σ

/-- The spin at the site `z`. -/
def siteSpin (z : Site) (σ : Config Λ) : ℝ := spin (extend σ (fun _ => true) z)

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

theorem spin_mul_self (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

theorem siteSpin_flip {z : Site} (hz : z ∈ Λ) (σ : Config Λ) : (siteSpin z fun x => !σ x) = -siteSpin z σ := by
  simp only [siteSpin, extend, hz, dite_true]
  exact spin_not _

theorem siteSpin_sq (z : Site) (σ : Config Λ) : siteSpin z σ ^ 2 = 1 := by rw [sq]; exact spin_mul_self _

theorem FlipInvariant.expect_odd (h : FlipInvariant μ) {f : Config Λ → ℝ} (hf : ∀ σ, (f fun x => !σ x) = -f σ) : expect μ f = 0 := by
  have hinv : Function.Involutive fun (σ : Config Λ) (x : Λ) => !σ x := fun σ => by funext x; simp
  have e : expect μ f = -expect μ f := by
    unfold expect
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv hinv.toPerm _ _ fun σ => ?_
    change μ σ * f σ = -((μ fun x => !σ x) * f fun x => !σ x)
    rw [h, hf]
    ring
  linarith

theorem expect_const (hμ1 : ∑ σ, μ σ = 1) (c : ℝ) : (expect μ fun _ => c) = c := by
  unfold expect
  rw [← sum_mul, hμ1, one_mul]

theorem siteSpin_update {z : Site} (hz : z ∈ Λ) (σ : Config Λ) (s : Bool) : siteSpin z (Function.update σ ⟨z, hz⟩ s) = spin s := by
  simp [siteSpin, extend, hz]

theorem siteSpin_update_ne {z : Site} {x : Λ} (hx : (x : Site) ≠ z) (σ : Config Λ) (s : Bool) :
    siteSpin z (Function.update σ x s) = siteSpin z σ := by
  unfold siteSpin
  congr 1
  refine extend_congr _ fun y hy => Function.update_of_ne ?_ _ _
  rintro rfl
  exact hx hy

/-- The spin at one site as a test function: without a field the gap is at most one. -/
theorem spectralGap_le_one (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1) (hflip : FlipInvariant μ) {z : Site} (hz : z ∈ Λ) :
    spectralGap μ ≤ 1 := by
  have h0 : expect μ (siteSpin z) = 0 := hflip.expect_odd fun σ => siteSpin_flip hz σ
  have hvar : variance μ (siteSpin z) = 1 := by
    unfold variance
    simp only [h0, sub_zero, siteSpin_sq]
    exact expect_const hμ1 1
  have h1 := h6_gap_poincare μ (fun σ => (hμ σ).le) _ le_rfl (siteSpin z)
  rw [hvar, mul_one] at h1
  refine h1.trans ?_
  unfold dirichletForm
  rw [sum_eq_single z]
  · refine (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (?_ : condVar μ {z} (siteSpin z) σ ≤ 1) (hμ σ).le).trans ?_
    · have h2 := h5_condVar_single μ hμ ⟨z, hz⟩ σ (siteSpin z)
      rw [siteSpin_update hz, siteSpin_update hz] at h2
      rw [h2]
      have p1 := hμ (Function.update σ ⟨z, hz⟩ true)
      have p2 := hμ (Function.update σ ⟨z, hz⟩ false)
      generalize μ (Function.update σ ⟨z, hz⟩ true) = a at *
      generalize μ (Function.update σ ⟨z, hz⟩ false) = b at *
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      simp only [spin, if_true, Bool.false_eq_true, if_false]
      nlinarith [sq_nonneg (a - b)]
    · simp only [mul_one]
      exact hμ1.le
  · intro x hx hxz
    refine sum_eq_zero fun σ _ => ?_
    have h2 := h5_condVar_single μ hμ ⟨x, hx⟩ σ (siteSpin z)
    rw [siteSpin_update_ne (x := ⟨x, hx⟩) hxz, siteSpin_update_ne (x := ⟨x, hx⟩) hxz, sub_self] at h2
    change μ σ * condVar μ {x} (siteSpin z) σ = 0
    rw [show condVar μ {x} (siteSpin z) σ = _ from h2]
    ring
  · exact fun h => absurd hz h

/-! ### The Markov property from the terms of the energy -/

theorem glue_single (x : Λ) (σ : Config Λ) (s : Bool) :
    h4_glue {(x : Site)} σ (fun _ => s) = Function.update σ x s := by
  funext y
  by_cases hy : y = x
  · subst hy
    simp [h4_glue]
  · have hy' : (y : Site) ≠ x := fun h => hy (Subtype.ext h)
    simp [h4_glue, hy', Function.update_of_ne hy]

theorem localAt_of_terms {ι : Type*} [DecidableEq ι] {E : Config Λ → ℝ} {Z : ℝ} (hZ : 0 < Z) (hE : ∀ σ, μ σ = Real.exp (E σ) / Z)
    (B : Finset ι) (T : ι → Config Λ → ℝ) (D : ι → Finset Site) (hEB : ∀ σ, E σ = ∑ b ∈ B, T b σ)
    (hD : ∀ b ∈ B, DependsOn (D b) (T b)) {adj : Site → Site → Prop}
    (h : ∀ b ∈ B, ∀ x ∈ D b, ∀ y ∈ D b, y ∈ Λ ∧ (y = x ∨ adj x y)) : LocalAt μ adj := by
  classical
  intro x σ τ hστ s
  set O : Finset Site := Λ.filter (adj x) with hO
  have h1 : τ ∈ agree O σ := mem_agree.mpr fun y hy => (hστ y (mem_filter.mp hy).2).symm
  have h2 : σ ∈ agree O τ := mem_agree.mpr fun y hy => hστ y (mem_filter.mp hy).2
  have hrest : ∀ b ∈ B, b ∉ (∅ : Finset ι) → Disjoint (D b) {(x : Site)} ∨ D b ⊆ {(x : Site)} ∪ O := fun b hb _ => by
    by_cases hx : (x : Site) ∈ D b
    · refine .inr fun y hy => ?_
      obtain ⟨hyΛ, rfl | hxy⟩ := h b hb x hx y hy
      · exact mem_union_left _ (mem_singleton_self _)
      · exact mem_union_right _ (mem_filter.mpr ⟨hyΛ, hxy⟩)
    · exact .inl (disjoint_singleton_right.mpr hx)
  have key : ∀ t : Bool, E (Function.update σ x s) + E (Function.update τ x t) = E (Function.update τ x s) + E (Function.update σ x t) := by
    intro t
    have k1 := second_difference_le (empty_subset B) T D hD (β := 0) (fun b hb => absurd hb (notMem_empty b)) hrest h1
      (fun _ => s) (fun _ => t)
    have k2 := second_difference_le (empty_subset B) T D hD (β := 0) (fun b hb => absurd hb (notMem_empty b)) hrest h2
      (fun _ => s) (fun _ => t)
    simp only [glue_single, ← hEB, card_empty, Nat.cast_zero, zero_mul] at k1 k2
    linarith
  have key' : ∀ t : Bool, μ (Function.update σ x s) * μ (Function.update τ x t) = μ (Function.update τ x s) * μ (Function.update σ x t) := by
    intro t
    rw [hE, hE, hE, hE, div_mul_div_comm, div_mul_div_comm, ← Real.exp_add, ← Real.exp_add, key t]
  rw [mul_add, mul_add, key' true, key' false]

/-! ### Sums over two cubes -/

theorem expect_sum_mul_sum {ι : Type*} (s t : Finset ι) (f g : ι → Config Λ → ℝ) :
    (expect μ fun σ => (∑ x ∈ s, f x σ) * ∑ y ∈ t, g y σ) = ∑ x ∈ s, ∑ y ∈ t, expect μ fun σ => f x σ * g y σ := by
  unfold expect
  have h : ∀ σ : Config Λ, μ σ * ((∑ x ∈ s, f x σ) * ∑ y ∈ t, g y σ) = ∑ x ∈ s, ∑ y ∈ t, μ σ * (f x σ * g y σ) := fun σ => by
    rw [sum_mul_sum, mul_sum]
    exact sum_congr rfl fun x _ => mul_sum _ _ _
  rw [sum_congr rfl fun σ _ => h σ, sum_comm]
  exact sum_congr rfl fun x _ => sum_comm

theorem card_torusBox (m : ℕ) : (torusBox m).card = m ^ 3 := by simp [torusBox, Fintype.card_piFinset]

theorem mem_cube {r : ℕ} {x : Site} : x ∈ cube r ↔ ∀ i, -(r : ℤ) ≤ x i ∧ x i ≤ r := by simp [cube, Fintype.mem_piFinset]

/-- The sum of a nonnegative translation invariant kernel over a cube of side `m`. -/
theorem sum_box_le {G : Site → ℝ} (hG : ∀ z, 0 ≤ G z) (m : ℕ) (w : Site) :
    ∑ x ∈ torusBox m, ∑ y ∈ torusBox m, G (y + w - (x + w)) ≤ (m : ℝ) ^ 3 * ∑ z ∈ cube m, G z := by
  classical
  have h : ∀ x ∈ torusBox m, ∑ y ∈ torusBox m, G (y + w - (x + w)) ≤ ∑ z ∈ cube m, G z := fun x hx => by
    rw [← sum_image (s := torusBox m) (g := fun y => y + w - (x + w)) (f := G) fun a _ b _ hab => by simpa using hab]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hG z
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    refine mem_cube.mpr fun i => ?_
    have h1 := mem_torusBox.mp hx i
    have h2 := mem_torusBox.mp hy i
    simp only [Pi.sub_apply, Pi.add_apply]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, card_torusBox, nsmul_eq_mul]
  push_cast
  exact le_rfl

theorem gap_le_of_exp {γ c : ℝ} {k : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc : 0 < c) (hk : 1 ≤ k)
    (h : c ≤ 2 * Real.exp (-(2 * k * √(γ / (36 + γ))))) : γ ≤ 37 * Real.log (2 / c) ^ 2 / (4 * (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 2 * k * √(γ / (36 + γ)) ≤ Real.log (2 / c) := by
    have h2 : c / 2 ≤ Real.exp (-(2 * k * √(γ / (36 + γ)))) := by linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_exp] at h3
    rw [show 2 / c = (c / 2)⁻¹ by rw [inv_div], Real.log_inv]
    linarith
  have h2 : γ / 37 ≤ γ / (36 + γ) := div_le_div_of_nonneg_left hγ0 (by linarith) (by linarith)
  have h3 : (2 * k * √(γ / (36 + γ))) ^ 2 = 4 * (k : ℝ) ^ 2 * (γ / (36 + γ)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h4 : 4 * (k : ℝ) ^ 2 * (γ / (36 + γ)) ≤ Real.log (2 / c) ^ 2 := by
    rw [← h3]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ) ^ 2)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem sum_siteSpin_dependsOn (m : ℕ) (w : Site) :
    DependsOn (Λ := Λ) ((torusBox m).image fun x => x + w) fun σ => ∑ x ∈ torusBox m, siteSpin (x + w) σ := fun σ τ h =>
  sum_congr rfl fun x hx => by
    unfold siteSpin
    rw [extend_congr _ fun y hy => h y (mem_image.mpr ⟨x, hx, hy.symm⟩)]

/-- The upper bound for the gap from the pair correlations between two cubes of side `m`. -/
theorem gap_of_pair (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1) (hflip : FlipInvariant μ)
    (adj : Site → Site → Prop) [DecidableRel adj] (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hlocal : LocalAt μ adj) (hdeg : ∀ x ∈ Λ, (Λ.filter (adj x)).card ≤ 6)
    {q : ℕ} (colour : Site → Fin q) (hcolour : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → colour x ≠ colour y)
    (r : Site → ℤ) (hr : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → |r x - r y| ≤ 1) {m : ℕ} (hm : 1 ≤ m) {w : Site}
    (hA : ∀ x ∈ torusBox m, x ∈ Λ ∧ r x ≤ 0) (hB : ∀ x ∈ torusBox m, x + w ∈ Λ ∧ 2 * (m : ℤ) < r (x + w))
    {a c C : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : 0 < C)
    (hlow : ∀ x ∈ torusBox m, ∀ y ∈ torusBox m, c * a ≤ expect μ fun σ => siteSpin x σ * siteSpin (y + w) σ)
    (hU : (expect μ fun σ => (∑ x ∈ torusBox m, siteSpin x σ) ^ 2) ≤ C * a * (m : ℝ) ^ 6)
    (hV : (expect μ fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤ C * a * (m : ℝ) ^ 6)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * q * k ≤ 2 * m) :
    spectralGap μ ≤ 37 * Real.log (2 / (c / C)) ^ 2 / (4 * (k : ℝ) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : Site) ∈ torusBox m := mem_torusBox.mpr fun i => ⟨le_rfl, by change (0 : ℤ) < m; omega⟩
  have hUV : c * a * (m : ℝ) ^ 6 ≤ expect μ fun σ => (∑ x ∈ torusBox m, siteSpin x σ) * ∑ x ∈ torusBox m, siteSpin (x + w) σ := by
    rw [expect_sum_mul_sum _ _ siteSpin fun y => siteSpin (y + w)]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun x hx => sum_le_sum fun y hy => hlow x hx y hy)
    simp only [sum_const, card_torusBox, nsmul_eq_mul]
    push_cast
    ring
  have hT : √(expect μ fun σ => (∑ x ∈ torusBox m, siteSpin x σ) ^ 2) * √(expect μ fun σ => (∑ x ∈ torusBox m, siteSpin (x + w) σ) ^ 2) ≤
      C * a * (m : ℝ) ^ 6 := by
    refine (mul_le_mul (Real.sqrt_le_sqrt hU) (Real.sqrt_le_sqrt hV) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    exact Real.mul_self_sqrt (by positivity)
  have hUdep : DependsOn (Λ := Λ) (torusBox m) fun σ => ∑ x ∈ torusBox m, siteSpin x σ := fun σ τ h => by
    have := sum_siteSpin_dependsOn (Λ := Λ) m 0 σ τ
    simp only [add_zero, image_id'] at this
    exact this h
  refine gap_le_of_exp (gu_gap_nonneg hμ) (spectralGap_le_one hμ hμ1 hflip (hA 0 h0).1) (div_pos hc hC) hk1 ?_
  refine gap_upper hμ hμ1 adj hsymm hirr hlocal hdeg colour hcolour r hr (2 * m) (A := torusBox m) (B := (torusBox m).image fun x => x + w)
    (fun x hx => (hA x hx).2) (fun x hx => ?_) hUdep (sum_siteSpin_dependsOn m w) (hflip.expect_odd fun σ => ?_)
    (hflip.expect_odd fun σ => ?_) (div_pos hc hC) (lt_of_lt_of_le (by positivity) hUV) (le_trans ?_ hUV) k hk
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact_mod_cast (hB y hy).2
  · rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => siteSpin_flip (hA x hx).1 σ
  · rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => siteSpin_flip (hB x hx).1 σ
  · refine (mul_le_mul_of_nonneg_left hT (by positivity)).trans (le_of_eq ?_)
    field_simp

theorem gap_rate {γ B : ℝ} (hB : 0 ≤ B) {k R M : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) (hkR : R ≤ M * k) (h : γ ≤ B / (4 * (k : ℝ) ^ 2)) :
    γ ≤ B * (M : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : (R : ℝ) ≤ M * k := by exact_mod_cast hkR
  have h2 : (R : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hR0.le h1 2
  refine h.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left h2 hB
  have h4 : 0 ≤ B * ((M : ℝ) ^ 2 * (k : ℝ) ^ 2) := by positivity
  nlinarith

end CriticalGlauber
