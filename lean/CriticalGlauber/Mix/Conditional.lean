-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Cylinder
public import CriticalGlauber.Proofs.EntropySplit

/-!
# Two blocks inside a set, given the spins outside

For a positive law `μ` on the configurations of `Λ` and a set `V ⊆ Λ`, the law given the spins outside `V` is a positive law on the
configurations of `Λ ∩ V` (`condLaw`).  The two-block inequalities for the entropy and the variance hold for it.  Averaged over the spins
outside they read `H(V) ≤ exp (2 K) (H(V ∖ W) + H(V ∖ U))`, if `Dec μ (Λ ∖ V) U W K`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

/-- The law of the spins in `Λ ∩ A` given the spins of `σ` outside `A`. -/
def condLaw (μ : Config Λ → ℝ) (A : Finset Site) (σ : Config Λ) (ρ : Config (Λ ∩ A)) : ℝ :=
  condMeasure μ A σ (h4_glue A σ ρ)

theorem condLaw_eq (μ : Config Λ → ℝ) (A : Finset Site) (σ : Config Λ) (ρ : Config (Λ ∩ A)) :
    condLaw μ A σ ρ = μ (h4_glue A σ ρ) / ∑ τ ∈ fiber A σ, μ τ := by
  rw [condLaw, condMeasure, ite_eq_left (h4_glue_mem_fiber A σ ρ)]

theorem condLaw_pos (hμ : ∀ σ, 0 < μ σ) (A : Finset Site) (σ : Config Λ) (ρ : Config (Λ ∩ A)) : 0 < condLaw μ A σ ρ := by
  rw [condLaw_eq]
  exact div_pos (hμ _) (fiber_mass_pos hμ A σ)

theorem condLaw_sum (hμ : ∀ σ, 0 < μ σ) (A : Finset Site) (σ : Config Λ) : ∑ ρ, condLaw μ A σ ρ = 1 := by
  rw [← h2_sum_condMeasure μ hμ A σ]
  exact (h4_sum_fiber A σ _ fun τ hτ => h4_condMeasure_zero μ A σ τ hτ).symm

theorem expect_condLaw (μ : Config Λ → ℝ) (A : Finset Site) (σ : Config Λ) (f : Config Λ → ℝ) :
    expect (condMeasure μ A σ) f = expect (condLaw μ A σ) fun ρ => f (h4_glue A σ ρ) :=
  h4_expect_transfer A σ _ _ (h4_condMeasure_zero μ A σ) (fun _ => rfl) f

theorem condMeasure_condLaw (hμ : ∀ σ, 0 < μ σ) {A B : Finset Site} (hB : B ⊆ A) (σ : Config Λ) (ρ ρ' : Config (Λ ∩ A)) :
    condMeasure μ B (h4_glue A σ ρ) (h4_glue A σ ρ') = condMeasure (condLaw μ A σ) B ρ ρ' := by
  have hc := fiber_mass_pos hμ A σ
  have h : ∀ ρ, μ (h4_glue A σ ρ) = (∑ τ ∈ fiber A σ, μ τ) * condLaw μ A σ ρ := fun ρ => by
    rw [condLaw_eq, mul_div_cancel₀ _ hc.ne']
  unfold condMeasure
  rw [h4_sum_sub A σ _ (h4_fiber_glue_subset A σ ρ B hB)]
  simp only [h4_glue_mem_fiber_glue, h]
  split_ifs with hmem
  · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc.ne'
  · rfl

theorem expect_cond_glue (hμ : ∀ σ, 0 < μ σ) {A B : Finset Site} (hB : B ⊆ A) (σ : Config Λ) (ρ : Config (Λ ∩ A))
    (g : Config Λ → ℝ) : expect (condMeasure μ B (h4_glue A σ ρ)) g =
      expect (condMeasure (condLaw μ A σ) B ρ) fun ρ' => g (h4_glue A σ ρ') :=
  h4_expect_transfer A σ _ _ (fun _ ht => h4_condMeasure_zero _ _ _ _ fun hh => ht (h4_fiber_glue_subset A σ ρ _ hB hh))
    (condMeasure_condLaw hμ hB σ ρ) g

/-- The mean of a conditional entropy, given the spins outside a larger set. -/
theorem expect_localEnt_condLaw (hμ : ∀ σ, 0 < μ σ) {A B : Finset Site} (hB : B ⊆ A) (σ : Config Λ) (f : Config Λ → ℝ) :
    expect (condLaw μ A σ) (localEnt (condLaw μ A σ) B fun ρ => f (h4_glue A σ ρ)) = expect (condMeasure μ A σ) (localEnt μ B f) := by
  rw [expect_condLaw]
  refine congrArg _ (funext fun ρ => ?_)
  unfold localEnt entropy
  rw [expect_cond_glue hμ hB, expect_cond_glue hμ hB]

theorem expect_condVar_condLaw (hμ : ∀ σ, 0 < μ σ) {A B : Finset Site} (hB : B ⊆ A) (σ : Config Λ) (f : Config Λ → ℝ) :
    expect (condLaw μ A σ) (condVar (condLaw μ A σ) B fun ρ => f (h4_glue A σ ρ)) = expect (condMeasure μ A σ) (condVar μ B f) := by
  rw [expect_condLaw]
  refine congrArg _ (funext fun ρ => ?_)
  unfold condVar variance
  rw [expect_cond_glue hμ hB, expect_cond_glue hμ hB]

/-! ### The probabilities of two assignments -/

/-- The configuration that is `b` on `U`, `e` on `W` and `σ` elsewhere. -/
def pasteTwo (U W : Finset Site) (b e : Site → Bool) (σ : Config Λ) : Config Λ :=
  fun x => if (x : Site) ∈ U then b x else if (x : Site) ∈ W then e x else σ x

theorem marginalProb_cond (μ : Config Λ → ℝ) {V B : Finset Site} (hB : B ⊆ V) {σ σ' : Config Λ} (hσ : σ' ∈ agree (Λ \ V) σ)
    {b : Site → Bool} (hb : ∀ x : Λ, (x : Site) ∈ B → σ' x = b x) :
    marginalProb (condLaw μ V σ) B b = mass μ (Λ \ V ∪ B) σ' / mass μ (Λ \ V) σ' := by
  have hZ : ∑ τ ∈ fiber V σ, μ τ = mass μ (Λ \ V) σ' := by
    rw [mass_congr hσ, mass]
    exact sum_congr (ext fun τ => mem_fiber_iff_agree V σ τ) fun _ _ => rfl
  have h : ∑ ρ ∈ univ.filter (fun ρ : Config (Λ ∩ V) => ∀ x : (Λ ∩ V : Finset Site), (x : Site) ∈ B → ρ x = b x),
      μ (h4_glue V σ ρ) = mass μ (Λ \ V ∪ B) σ' := by
    rw [mass, sum_filter]
    have hsub : agree (Λ \ V ∪ B) σ' ⊆ fiber V σ := fun τ hτ => by
      rw [mem_fiber_iff_agree, ← agree_congr hσ]
      exact ((agree_union _ _ _ _).mp hτ).1
    rw [h4_sum_sub V σ _ hsub]
    refine sum_congr rfl fun ρ _ => if_congr ?_ rfl rfl
    rw [agree_union, ← h4_glue_agree V σ ρ B hB, agree_congr hσ, ← mem_fiber_iff_agree]
    refine ⟨fun hh => ⟨h4_glue_mem_fiber V σ ρ, mem_agree.mpr fun x hx => (hh x hx).trans (hb x hx).symm⟩, fun hh x hx => ?_⟩
    exact (mem_agree.mp hh.2 x hx).trans (hb x hx)
  unfold marginalProb
  simp only [condLaw_eq]
  rw [← sum_div, h, hZ]

theorem jointProb_eq_marginal {Λ' : Finset Site} (ν : Config Λ' → ℝ) (U W : Finset Site) (b e c : Site → Bool)
    (hU : ∀ x ∈ Λ', x ∈ U → c x = b x) (hW : ∀ x ∈ Λ', x ∈ W → c x = e x) : jointProb ν U W b e = marginalProb ν (U ∪ W) c := by
  unfold jointProb marginalProb
  refine sum_congr (ext fun τ => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_union]
  exact ⟨fun h x hx => hx.elim (fun hx => (h.1 x hx).trans (hU x x.2 hx).symm) fun hx => (h.2 x hx).trans (hW x x.2 hx).symm,
    fun h => ⟨fun x hx => (h x (.inl hx)).trans (hU x x.2 hx), fun x hx => (h x (.inr hx)).trans (hW x x.2 hx)⟩⟩

/-- `Dec` gives the estimate for the logarithm in the form of the two-block inequalities. -/
theorem Dec.abs_log_le (hμ : ∀ σ, 0 < μ σ) {V U W : Finset Site} (hU : U ⊆ V) (hW : W ⊆ V) (hUW : Disjoint U W) {K : ℝ}
    (h : Dec μ (Λ \ V) U W K) (σ : Config Λ) (b e : Site → Bool) :
    |Real.log (jointProb (condLaw μ V σ) U W b e / (marginalProb (condLaw μ V σ) U b * marginalProb (condLaw μ V σ) W e))| ≤ K := by
  set σ' : Config Λ := pasteTwo U W b e σ with hσ'
  have hbU : ∀ x : Λ, (x : Site) ∈ U → σ' x = b x := fun x hx => by simp [hσ', pasteTwo, hx]
  have heW : ∀ x : Λ, (x : Site) ∈ W → σ' x = e x := fun x hx => by
    simp [hσ', pasteTwo, hx, disjoint_right.mp hUW hx]
  have hO : σ' ∈ agree (Λ \ V) σ := mem_agree.mpr fun x hx => by
    have hxV := (mem_sdiff.mp hx).2
    rw [hσ', pasteTwo, if_neg fun h => hxV (hU h), if_neg fun h => hxV (hW h)]
  set c : Site → Bool := extend σ' fun _ => false with hc
  have hcσ : ∀ x : Λ, c x = σ' x := fun x => by simp [hc, extend, x.property]
  have hj : jointProb (condLaw μ V σ) U W b e = mass μ (Λ \ V ∪ (U ∪ W)) σ' / mass μ (Λ \ V) σ' := by
    rw [jointProb_eq_marginal _ U W b e c (fun x hx hxU => ?_) (fun x hx hxW => ?_)]
    · exact marginalProb_cond μ (union_subset hU hW) hO fun x _ => (hcσ x).symm
    · exact (hcσ ⟨x, (mem_inter.mp hx).1⟩).trans (hbU ⟨x, (mem_inter.mp hx).1⟩ hxU)
    · exact (hcσ ⟨x, (mem_inter.mp hx).1⟩).trans (heW ⟨x, (mem_inter.mp hx).1⟩ hxW)
  rw [hj, marginalProb_cond μ hU hO hbU, marginalProb_cond μ hW hO heW, ← union_assoc]
  obtain ⟨hl, hu⟩ := h σ'
  have p₀ := mass_pos hμ (Λ \ V) σ'
  have p₁ := mass_pos hμ (Λ \ V ∪ U) σ'
  have p₂ := mass_pos hμ (Λ \ V ∪ W) σ'
  have p₃ := mass_pos hμ (Λ \ V ∪ U ∪ W) σ'
  generalize mass μ (Λ \ V) σ' = m₀ at *
  generalize mass μ (Λ \ V ∪ U) σ' = m₁ at *
  generalize mass μ (Λ \ V ∪ W) σ' = m₂ at *
  generalize mass μ (Λ \ V ∪ U ∪ W) σ' = m₃ at *
  have hq : m₃ / m₀ / (m₁ / m₀ * (m₂ / m₀)) = m₃ * m₀ / (m₁ * m₂) := by field_simp
  rw [hq]
  have hpos : 0 < m₃ * m₀ / (m₁ * m₂) := by positivity
  rw [abs_le, Real.le_log_iff_exp_le hpos, Real.log_le_iff_le_exp hpos]
  exact ⟨(le_div_iff₀ (by positivity)).mpr hl, (div_le_iff₀ (by positivity)).mpr hu⟩

/-! ### The two-block inequalities -/

private theorem sdiff_child {V U W : Finset Site} (hV : V ⊆ Λ) (hU : U ⊆ V) : (Λ ∩ V) \ (V \ U) = U := by
  ext x
  simp only [mem_sdiff, mem_inter, not_and, not_not]
  exact ⟨fun h => h.2 h.1.2, fun h => ⟨⟨hV (hU h), hU h⟩, fun _ => h⟩⟩

theorem entropy_two_block (hμ : ∀ σ, 0 < μ σ) {V U W : Finset Site} (hV : V ⊆ Λ) (hU : U ⊆ V) (hW : W ⊆ V)
    (hUW : Disjoint U W) {K : ℝ} (h : Dec μ (Λ \ V) U W K) {f : Config Λ → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    expect μ (localEnt μ V f) ≤
      Real.exp (2 * K) * (expect μ (localEnt μ (V \ W) f) + expect μ (localEnt μ (V \ U) f)) := by
  have hcov : Λ ∩ V ⊆ V \ W ∪ V \ U := fun x hx => by
    have hxV := (mem_inter.mp hx).2
    rw [mem_union, mem_sdiff, mem_sdiff]
    by_cases hxW : x ∈ W
    · exact .inr ⟨hxV, disjoint_right.mp hUW hxW⟩
    · exact .inl ⟨hxV, hxW⟩
  have hpoint : ∀ σ, localEnt μ V f σ ≤ Real.exp (2 * K) *
      (expect (condMeasure μ V σ) (localEnt μ (V \ W) f) + expect (condMeasure μ V σ) (localEnt μ (V \ U) f)) := fun σ => by
    have hs := entropy_split (condLaw_pos hμ V σ) (condLaw_sum hμ V σ) (V \ W) (V \ U) hcov (K := K) (fun b e _ => by
      rw [sdiff_child (W := W) hV hU, sdiff_child (W := U) hV hW]
      exact h.abs_log_le hμ hU hW hUW σ b e) (f := fun ρ => f (h4_glue V σ ρ)) fun _ => hf _
    rw [expect_localEnt_condLaw hμ sdiff_subset, expect_localEnt_condLaw hμ sdiff_subset, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)] at hs
    refine le_trans (le_of_eq ?_) hs
    unfold localEnt entropy
    rw [expect_condLaw, expect_condLaw]
  refine (expect_mono hμ hpoint).trans_eq ?_
  rw [h6_expect_const_mul, ← expect_cond hμ V (localEnt μ (V \ W) f), ← expect_cond hμ V (localEnt μ (V \ U) f)]
  congr 1
  unfold expect
  simp only [mul_add, sum_add_distrib]

theorem variance_two_block (hμ : ∀ σ, 0 < μ σ) {V U W : Finset Site} (hV : V ⊆ Λ) (hU : U ⊆ V) (hW : W ⊆ V)
    (hUW : Disjoint U W) {K : ℝ} (hK : 0 ≤ K) (h : Dec μ (Λ \ V) U W K) (f : Config Λ → ℝ) :
    expect μ (condVar μ V f) ≤
      Real.exp (2 * K) * (expect μ (condVar μ (V \ W) f) + expect μ (condVar μ (V \ U) f)) := by
  have hcov : Λ ∩ V ⊆ V \ W ∪ V \ U := fun x hx => by
    have hxV := (mem_inter.mp hx).2
    rw [mem_union, mem_sdiff, mem_sdiff]
    by_cases hxW : x ∈ W
    · exact .inr ⟨hxV, disjoint_right.mp hUW hxW⟩
    · exact .inl ⟨hxV, hxW⟩
  have hpoint : ∀ σ, condVar μ V f σ ≤ Real.exp (2 * K) *
      (expect (condMeasure μ V σ) (condVar μ (V \ W) f) + expect (condMeasure μ V σ) (condVar μ (V \ U) f)) := fun σ => by
    have hs := variance_split (condLaw_pos hμ V σ) (condLaw_sum hμ V σ) (V \ W) (V \ U) hcov hK (fun b e _ => by
      rw [sdiff_child (W := W) hV hU, sdiff_child (W := U) hV hW]
      exact h.abs_log_le hμ hU hW hUW σ b e) (fun ρ => f (h4_glue V σ ρ))
    rw [expect_condVar_condLaw hμ sdiff_subset, expect_condVar_condLaw hμ sdiff_subset, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)] at hs
    have hn : 0 ≤ expect (condMeasure μ V σ) (condVar μ (V \ W) f) + expect (condMeasure μ V σ) (condVar μ (V \ U) f) :=
      add_nonneg (h6_expect_nonneg _ (h6_condMeasure_nonneg μ (fun σ => (hμ σ).le) V σ) _ fun τ => condVar_nonneg hμ _ f τ)
        (h6_expect_nonneg _ (h6_condMeasure_nonneg μ (fun σ => (hμ σ).le) V σ) _ fun τ => condVar_nonneg hμ _ f τ)
    refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hn))
    unfold condVar variance
    rw [expect_condLaw, expect_condLaw]
  refine (expect_mono hμ hpoint).trans_eq ?_
  rw [h6_expect_const_mul, ← expect_cond hμ V (condVar μ (V \ W) f), ← expect_cond hμ V (condVar μ (V \ U) f)]
  congr 1
  unfold expect
  simp only [mul_add, sum_add_distrib]

/-! ### Sets with at most one site -/

theorem localEnt_empty (hμ : ∀ σ, 0 < μ σ) (f : Config Λ → ℝ) (σ : Config Λ) : localEnt μ ∅ f σ = 0 := by
  have hc : ∀ g : Config Λ → ℝ, expect (condMeasure μ ∅ σ) g = g σ := fun g => by
    have hf : fiber ∅ σ = {σ} := ext fun τ => by
      rw [h4_mem_fiber_iff, mem_singleton]
      exact ⟨fun h => funext fun x => h x (notMem_empty _), fun h x _ => by rw [h]⟩
    unfold expect condMeasure
    rw [hf]
    simp [(hμ σ).ne']
  rw [localEnt, entropy, hc, hc, sub_self]

theorem condVar_empty (hμ : ∀ σ, 0 < μ σ) (f : Config Λ → ℝ) (σ : Config Λ) : condVar μ ∅ f σ = 0 := by
  have hc : ∀ g : Config Λ → ℝ, expect (condMeasure μ ∅ σ) g = g σ := fun g => by
    have hf : fiber ∅ σ = {σ} := ext fun τ => by
      rw [h4_mem_fiber_iff, mem_singleton]
      exact ⟨fun h => funext fun x => h x (notMem_empty _), fun h x _ => by rw [h]⟩
    unfold expect condMeasure
    rw [hf]
    simp [(hμ σ).ne']
  rw [condVar, variance, hc, hc, sub_self, zero_pow two_ne_zero]

end

end CriticalGlauber
