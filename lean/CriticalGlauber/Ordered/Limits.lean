-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Bridge

/-!
# The limit in the definition of the correlation length

By the second inequality of Griffiths `G(x + y) ≥ G(x) G(y)`, so `-log G(n e₁)` is subadditive.  For `β > 0` all these correlations are positive.
So the limit in the definition of `correlationLength` exists for every `β > 0`.
-/

@[expose] public section

namespace CriticalGlauber.Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The couplings `J` with an additional coupling `t` between `a` and `b`. -/
def addPair (J : V → V → ℝ) (a b : V) (t : ℝ) (u v : V) : ℝ := J u v + if u = a ∧ v = b then 2 * t else 0

theorem spinPair_cases (a b : V) (σ : V → Bool) : spin (σ a) * spin (σ b) = 1 ∨ spin (σ a) * spin (σ b) = -1 := by
  cases σ a <;> cases σ b <;> norm_num [spin]

theorem weight_addPair (J : V → V → ℝ) (g : V → ℝ) (a b : V) (t : ℝ) (σ : V → Bool) :
    weight (addPair J a b t) g σ = weight J g σ * (Real.cosh t + Real.sinh t * (spin (σ a) * spin (σ b))) := by
  have hinter : interaction (addPair J a b t) g σ = interaction J g σ + t * (spin (σ a) * spin (σ b)) := by
    unfold interaction
    have h1 : ∑ u, ∑ v, addPair J a b t u v * (spin (σ u) * spin (σ v)) =
        ∑ u, ∑ v, J u v * (spin (σ u) * spin (σ v)) + 2 * t * (spin (σ a) * spin (σ b)) := by
      simp only [addPair, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro v _ hv
        simp [hv]
      · simp
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ => by simp [hu]
      · simp
    rw [h1]
    ring
  unfold weight
  rw [hinter, Real.exp_add]
  congr 1
  rcases spinPair_cases a b σ with h | h <;> rw [h]
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- The second inequality of Griffiths, for one factor of two spins. -/
theorem gibbsMean_mul_pair_ge (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (e : V → ℕ) (a b : V) :
    gibbsMean J g (spinProd e) * gibbsMean J g (fun σ => spin (σ a) * spin (σ b)) ≤
      gibbsMean J g fun σ => spinProd e σ * (spin (σ a) * spin (σ b)) := by
  have hJJ : ∀ u v, J u v ≤ addPair J a b 1 u v := fun u v => by
    unfold addPair
    split_ifs <;> linarith
  have h := gibbsMean_spinProd_mono J _ hJ hJJ g g hg (fun _ => le_rfl) e
  have hd : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hZ := partitionFn_pos J g
  have hZ'pos := partitionFn_pos (addPair J a b 1) g
  have hZ' : partitionFn (addPair J a b 1) g =
      Real.cosh 1 * partitionFn J g + Real.sinh 1 * ∑ σ, weight J g σ * (spin (σ a) * spin (σ b)) := by
    rw [partitionFn, partitionFn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [weight_addPair]; ring
  have hP' : ∑ σ, weight (addPair J a b 1) g σ * spinProd e σ = Real.cosh 1 * ∑ σ, weight J g σ * spinProd e σ +
      Real.sinh 1 * ∑ σ, weight J g σ * (spinProd e σ * (spin (σ a) * spin (σ b))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by rw [weight_addPair]; ring
  unfold gibbsMean at h ⊢
  rw [hP', hZ'] at h
  rw [hZ'] at hZ'pos
  generalize partitionFn J g = Z at *
  generalize ∑ σ, weight J g σ * spinProd e σ = P at *
  generalize ∑ σ, weight J g σ * (spin (σ a) * spin (σ b)) = S at *
  generalize ∑ σ, weight J g σ * (spinProd e σ * (spin (σ a) * spin (σ b))) = Q at *
  rw [div_le_div_iff₀ hZ hZ'pos] at h
  have h1 : Real.sinh 1 * (P * S) ≤ Real.sinh 1 * (Q * Z) := by linarith
  have h2 : P * S ≤ Q * Z := le_of_mul_le_mul_left h1 hd
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hZ]
  have h3 := mul_le_mul_of_nonneg_right h2 hZ.le
  linarith

/-- The correlation of two spins with a positive coupling is positive. -/
theorem gibbsMean_pair_pos (J : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) {a b : V} (hab : 0 < J a b) :
    0 < gibbsMean J g fun σ => spin (σ a) * spin (σ b) := by
  set J₀ : V → V → ℝ := fun u v => if u = a ∧ v = b then 0 else J u v with hJ₀def
  have hJ₀ : ∀ u v, 0 ≤ J₀ u v := fun u v => by
    simp only [hJ₀def]
    split_ifs
    · exact le_rfl
    · exact hJ u v
  have hJeq : J = addPair J₀ a b (J a b / 2) := by
    funext u v
    by_cases h : u = a ∧ v = b
    · simp only [addPair, hJ₀def, h, and_self, if_true]
      ring
    · simp only [addPair, hJ₀def, h, if_false, add_zero]
  set t := J a b / 2 with ht
  have hsinh : 0 < Real.sinh t := Real.sinh_pos_iff.mpr (by positivity)
  have hpair : (fun σ : V → Bool => spin (σ a) * spin (σ b)) = spinProd (∑ i, Pi.single (![a, b] i) 1) := by
    funext σ
    rw [← prod_spin_eq_spinProd ![a, b] σ, Fin.prod_univ_two]
    rfl
  have h0 : 0 ≤ ∑ σ, weight J₀ g σ * (spin (σ a) * spin (σ b)) := by
    have h := sum_weight_mul_spinProd_nonneg J₀ hJ₀ g hg (∑ i, Pi.single (![a, b] i) 1)
    rw [← hpair] at h
    exact h
  have h1 : ∑ σ, weight J g σ * (spin (σ a) * spin (σ b)) =
      Real.cosh t * ∑ σ, weight J₀ g σ * (spin (σ a) * spin (σ b)) + Real.sinh t * partitionFn J₀ g := by
    rw [partitionFn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h2 : weight J g σ = weight (addPair J₀ a b t) g σ := by rw [← hJeq]
    rw [h2, weight_addPair]
    have h3 : (spin (σ a) * spin (σ b)) * (spin (σ a) * spin (σ b)) = 1 := by
      rcases spinPair_cases a b σ with h | h <;> rw [h] <;> norm_num
    linear_combination (weight J₀ g σ * Real.sinh t) * h3
  unfold gibbsMean
  rw [h1]
  have hZ₀ := partitionFn_pos J₀ g
  have hc := Real.cosh_pos t
  exact div_pos (by positivity) (partitionFn_pos J g)

end CriticalGlauber.Ising

namespace CriticalGlauber

open Filter Topology

theorem boxCorr_pair (β : ℝ) (Λ : Finset Site) {a b : Site} (ha : a ∈ Λ) (hb : b ∈ Λ) : CriticalGlauber.Ising.boxCorr β Λ ![a, b] =
    CriticalGlauber.Ising.gibbsMean (fun u v : Λ => CriticalGlauber.Ising.coupling β u v) (fun _ => 0) fun σ =>
      CriticalGlauber.Ising.spin (σ ⟨a, ha⟩) * CriticalGlauber.Ising.spin (σ ⟨b, hb⟩) := by
  have hext : ∀ (σ : Λ → Bool) (x : Site) (hx : x ∈ Λ), CriticalGlauber.Ising.extend Λ σ x = σ ⟨x, hx⟩ := fun σ x hx => dif_pos hx
  unfold CriticalGlauber.Ising.boxCorr CriticalGlauber.Ising.boxExpect
  congr 1
  funext σ
  simp only [Fin.prod_univ_two]
  change CriticalGlauber.Ising.spin (CriticalGlauber.Ising.extend Λ σ a) * CriticalGlauber.Ising.spin (CriticalGlauber.Ising.extend Λ σ b) = _
  rw [hext σ a ha, hext σ b hb]

/-- `G(x + y) ≥ G(x) G(y)`. -/
theorem pairCorr_mul_le {β : ℝ} (hβ : 0 ≤ β) (x y : Site) : pairCorr β x * pairCorr β y ≤ pairCorr β (x + y) := by
  have h1 := CriticalGlauber.Ising.tendsto_boxCorr hβ ![0, x]
  have h2 := CriticalGlauber.Ising.tendsto_boxCorr hβ ![x, x + y]
  have h3 := CriticalGlauber.Ising.tendsto_boxCorr hβ ![0, x + y]
  rw [CriticalGlauber.Ising.pair_shift hβ] at h2
  rw [pairCorr_eq hβ, pairCorr_eq hβ, pairCorr_eq hβ]
  refine le_of_tendsto_of_tendsto (h1.mul h2) h3 ?_
  obtain ⟨N, hN⟩ := CriticalGlauber.Ising.exists_cube ![0, x, x + y]
  filter_upwards [eventually_ge_atTop N] with n hn
  have m0 := hN n hn 0
  have m1 := hN n hn 1
  have m2 := hN n hn 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at m0 m1 m2
  set Λ := CriticalGlauber.Ising.cube n
  have hpair : ∀ a b : Λ, (fun σ : Λ → Bool => CriticalGlauber.Ising.spin (σ a) * CriticalGlauber.Ising.spin (σ b)) =
      CriticalGlauber.Ising.spinProd (∑ i, Pi.single (![a, b] i) 1) := fun a b => by
    funext σ
    rw [← CriticalGlauber.Ising.prod_spin_eq_spinProd ![a, b] σ, Fin.prod_univ_two]
    rfl
  rw [boxCorr_pair β Λ m0 m1, boxCorr_pair β Λ m1 m2, boxCorr_pair β Λ m0 m2, hpair ⟨0, m0⟩ ⟨x, m1⟩]
  refine (CriticalGlauber.Ising.gibbsMean_mul_pair_ge _ (fun u v => CriticalGlauber.Ising.coupling_nonneg hβ _ _) _ (fun _ => le_rfl) _ _ _).trans
    (le_of_eq ?_)
  congr 1
  funext σ
  rw [← hpair]
  simp only
  have h4 := CriticalGlauber.Ising.spin_mul_self (σ ⟨x, m1⟩)
  linear_combination (CriticalGlauber.Ising.spin (σ ⟨0, m0⟩) * CriticalGlauber.Ising.spin (σ ⟨x + y, m2⟩)) * h4

theorem pairCorr_unit_pos {β : ℝ} (hβ : 0 < β) (i : Fin 3) : 0 < pairCorr β (unitVec i) := by
  have h0 : (0 : Site) ∈ CriticalGlauber.Ising.cube 1 := CriticalGlauber.Ising.mem_cube.mpr fun j => by simp
  have h1 : unitVec i ∈ CriticalGlauber.Ising.cube 1 := CriticalGlauber.Ising.mem_cube.mpr fun j => by
    by_cases hj : j = i <;> simp [unitVec, hj]
  rw [pairCorr_eq hβ.le]
  refine lt_of_lt_of_le ?_ (CriticalGlauber.Ising.boxCorr_le_stateCorr hβ.le ![0, unitVec i] (n := 1) fun j => ?_)
  · rw [boxCorr_pair β _ h0 h1]
    refine CriticalGlauber.Ising.gibbsMean_pair_pos _ (fun u v => CriticalGlauber.Ising.coupling_nonneg hβ.le _ _) _ (fun _ => le_rfl) ?_
    have hadj : CriticalGlauber.Ising.Adjacent (0 : Site) (unitVec i) := (adjacent_iff _ _).mpr ⟨i, .inl (by rw [zero_add])⟩
    simp only [CriticalGlauber.Ising.coupling, hadj, if_true]
    exact hβ
  · fin_cases j
    · exact h0
    · exact h1

theorem pairCorr_zero {β : ℝ} (hβ : 0 ≤ β) : pairCorr β 0 = 1 := by
  rw [pairCorr_eq hβ]
  exact CriticalGlauber.Ising.pair_self hβ 0

theorem pairCorr_axis_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < pairCorr β ((n : ℤ) • unitVec 0) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, pairCorr_zero hβ.le]; exact one_pos
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul]
    exact lt_of_lt_of_le (mul_pos ih (pairCorr_unit_pos hβ 0)) (pairCorr_mul_le hβ.le _ _)

/-- For `β > 0` the limit in the definition of the correlation length exists. -/
theorem tendsto_correlationLength {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun n : ℕ => -Real.log (pairCorr β ((n : ℤ) • unitVec 0)) / n) atTop (𝓝 (correlationLength β)⁻¹) := by
  have hsub : Subadditive fun n : ℕ => -Real.log (pairCorr β ((n : ℤ) • unitVec 0)) := fun m n => by
    have hm := pairCorr_axis_pos hβ m
    have hn := pairCorr_axis_pos hβ n
    have h1 := Real.log_le_log (mul_pos hm hn) (pairCorr_mul_le hβ.le ((m : ℤ) • unitVec 0) ((n : ℤ) • unitVec 0))
    rw [Real.log_mul hm.ne' hn.ne', ← add_smul] at h1
    push_cast
    linarith
  have hbdd : BddBelow (Set.range fun n : ℕ => -Real.log (pairCorr β ((n : ℤ) • unitVec 0)) / n) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : pairCorr β ((n : ℤ) • unitVec 0) ≤ 1 := by
      rw [pairCorr_eq hβ.le]
      exact (le_abs_self _).trans (CriticalGlauber.Ising.abs_stateCorr_le_one hβ.le _)
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (pairCorr_axis_pos hβ n).le h1)) (Nat.cast_nonneg n)
  have h := hsub.tendsto_lim hbdd
  unfold correlationLength
  rwa [inv_inv, h.limUnder_eq]

end CriticalGlauber
