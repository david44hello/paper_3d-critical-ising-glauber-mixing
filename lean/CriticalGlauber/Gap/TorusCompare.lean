-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Gap.Free
public import CriticalGlauber.Torus.Patch

/-!
# The periodic box and a free cube in a chart

By Griffiths' inequality the pair correlations in the periodic box are at least those in a free cube `Q_R` with `2 R < L`.  By the
decoupling estimate the law of the spins in the middle of the chart is at most a constant times their law in the free cube.
-/

@[expose] public section

namespace CriticalGlauber.Ising

/-- Griffiths' inequality for a system that is embedded in a larger one with larger couplings. -/
theorem gibbsMean_pair_le_of_embedding {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (ι : W → V)
    (hι : Function.Injective ι) (J : W → W → ℝ) (J' : V → V → ℝ) (hJ : ∀ u v, 0 ≤ J u v) (hsymm : ∀ u v, J u v = J v u)
    (hJ' : ∀ u v, 0 ≤ J' u v) (hle : ∀ u v, J u v ≤ J' (ι u) (ι v)) (a b : W) :
    gibbsMean J (fun _ => 0) (fun σ => spin (σ a) * spin (σ b)) ≤
      gibbsMean J' (fun _ => 0) fun σ => spin (σ (ι a)) * spin (σ (ι b)) := by
  classical
  let p : V → Prop := fun v => v ∈ Set.range ι
  let e : {v // p v} ≃ W := (Equiv.ofInjective ι hι).symm
  have he : ∀ v : {v // p v}, ι (e v) = v := fun v => Equiv.apply_ofInjective_symm hι v
  let cut : V → V → ℝ := fun u v => if h : p u ∧ p v then J (e ⟨u, h.1⟩) (e ⟨v, h.2⟩) else 0
  have hcut0 : ∀ u v, 0 ≤ cut u v := fun u v => by
    simp only [cut]
    split_ifs
    · exact hJ _ _
    · exact le_rfl
  have hcutle : ∀ u v, cut u v ≤ J' u v := fun u v => by
    simp only [cut]
    split_ifs with h
    · have := hle (e ⟨u, h.1⟩) (e ⟨v, h.2⟩)
      rwa [he, he] at this
    · exact hJ' _ _
  have hcutsymm : ∀ u v, cut u v = cut v u := fun u v => by
    by_cases h : p u ∧ p v
    · simp only [cut, h, h.1, h.2, and_self, dite_true]
      exact hsymm _ _
    · have h' : ¬ (p v ∧ p u) := fun hh => h hh.symm
      simp only [cut, h, h', dite_false]
  have hpair : ∀ (U : Type _) [Fintype U] [DecidableEq U] (x y : U),
      (fun σ : U → Bool => spin (σ x) * spin (σ y)) = spinProd (∑ i, Pi.single (![x, y] i) 1) := fun U _ _ x y => by
    funext σ
    rw [← prod_spin_eq_spinProd ![x, y] σ, Fin.prod_univ_two]
    rfl
  let F : ({v // p v} → Bool) → ℝ := fun ξ => spin (ξ ⟨ι a, a, rfl⟩) * spin (ξ ⟨ι b, b, rfl⟩)
  have hinside : ∀ η, inducedField p cut (fun _ => 0) η = fun _ => 0 := by
    intro η
    funext u
    rw [inducedField, zero_add]
    exact Finset.sum_eq_zero fun v _ => by
      have h : ¬ (p u ∧ p v) := fun hh => v.2 hh.2
      simp only [cut, h, dite_false, zero_mul]
  have hsmall : gibbsMean (fun u v : {v // p v} => cut u v) (fun _ => 0) F =
      gibbsMean J (fun _ => 0) fun σ => spin (σ a) * spin (σ b) := by
    rw [← gibbsMean_relabel e (fun u v : {v // p v} => cut u v) J (fun _ => 0) (fun _ => 0) (fun u v => ?_) fun _ => rfl]
    · rfl
    · have h : p u ∧ p v := ⟨u.2, v.2⟩
      simp only [cut, h, and_self, dite_true, Subtype.coe_eta]
  calc gibbsMean J (fun _ => 0) (fun σ => spin (σ a) * spin (σ b))
      ≤ gibbsMean cut (fun _ => 0) fun σ => F fun v => σ v :=
        le_gibbsMean_of_conditional p cut hcutsymm (fun _ => 0) F _ fun η => by
          rw [hinside]
          refine le_of_eq (hsmall.symm.trans ?_)
          congr!
    _ = gibbsMean cut (fun _ => 0) fun σ => spin (σ (ι a)) * spin (σ (ι b)) := rfl
    _ ≤ _ := by
        rw [hpair]
        exact gibbsMean_spinProd_mono _ _ hcut0 hcutle _ _ (fun _ => le_rfl) (fun _ => le_rfl) _

end CriticalGlauber.Ising

namespace CriticalGlauber

open Finset

variable {L : ℕ}

/-! ### The periodic box as a finite system with a symmetric matrix of couplings -/

/-- The sum of the couplings of the bonds between `u` and `v`. -/
noncomputable def torusMatrix (L : ℕ) (J : Couplings) (u v : torusBox L) : ℝ :=
  ∑ i, ((if wrap L (u + unitVec i) = v then J u i else 0) + if wrap L (v + unitVec i) = u then J v i else 0)

theorem torusMatrix_symm (J : Couplings) (u v : torusBox L) : torusMatrix L J u v = torusMatrix L J v u :=
  sum_congr rfl fun _ _ => add_comm _ _

theorem torusMatrix_nonneg {J : Couplings} (hJ : ∀ x i, 0 ≤ J x i) (u v : torusBox L) : 0 ≤ torusMatrix L J u v :=
  sum_nonneg fun i _ => add_nonneg (by split_ifs; exacts [hJ _ _, le_rfl]) (by split_ifs; exacts [hJ _ _, le_rfl])

theorem torus_bond_sum (hL : 1 ≤ L) (J : Couplings) (s : torusBox L → ℝ) (i : Fin 3) (u : torusBox L) :
    ∑ v : torusBox L, (if wrap L (u + unitVec i) = v then J u i else 0) * (s u * s v) =
      J u i * (s u * s ⟨wrap L (u + unitVec i), wrap_mem hL _⟩) := by
  rw [sum_eq_single ⟨wrap L (u + unitVec i), wrap_mem hL _⟩]
  · simp
  · intro v _ hv
    rw [if_neg fun h => hv (Subtype.ext h.symm), zero_mul]
  · exact fun h => absurd (mem_univ _) h

theorem interaction_torus (hL : 1 ≤ L) (J : Couplings) (h : Site → ℝ) (σ : Config (torusBox L)) :
    CriticalGlauber.Ising.interaction (torusMatrix L J) (fun u => h u) σ = torusEnergy L J h σ := by
  set s : torusBox L → ℝ := fun u => spin (σ u) with hs
  set T : ℝ := ∑ i : Fin 3, ∑ u : torusBox L, J u i * (s u * s ⟨wrap L (u + unitVec i), wrap_mem hL _⟩) with hT
  have hswap : ∀ f : Fin 3 → torusBox L → torusBox L → ℝ, ∑ u, ∑ v, ∑ i, f i u v = ∑ i, ∑ u, ∑ v, f i u v := fun f =>
    (sum_congr rfl fun u _ => sum_comm).trans sum_comm
  have h1 : ∑ u : torusBox L, ∑ v : torusBox L, torusMatrix L J u v * (s u * s v) = T + T := by
    have e : ∀ u v : torusBox L, torusMatrix L J u v * (s u * s v) =
        ∑ i, ((if wrap L (u + unitVec i) = v then J u i else 0) * (s u * s v) +
          (if wrap L (v + unitVec i) = u then J v i else 0) * (s v * s u)) := fun u v => by
      rw [torusMatrix, sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp only [e]
    rw [hswap, hT, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun u _ => torus_bond_sum hL J s i u
    · rw [sum_comm]
      exact sum_congr rfl fun u _ => torus_bond_sum hL J s i u
  change (1 / 2) * ∑ u, ∑ v, torusMatrix L J u v * (s u * s v) + ∑ u : torusBox L, h u * s u = _
  rw [h1, torusEnergy]
  congr 1
  · rw [hT, ← two_mul, ← mul_assoc, one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coe_sort (torusBox L)]
    refine sum_congr rfl fun u _ => ?_
    rw [periodic_of_mem hL, periodic_eq hL]
    ring
  · rw [← sum_coe_sort (torusBox L)]
    exact sum_congr rfl fun u _ => by rw [periodic_of_mem hL]

theorem expect_torus (hL : 1 ≤ L) (J : Couplings) (h : Site → ℝ) (F : Config (torusBox L) → ℝ) :
    expect (torusMeasure L J h) F = CriticalGlauber.Ising.gibbsMean (torusMatrix L J) (fun u => h u) F := by
  unfold expect torusMeasure CriticalGlauber.Ising.gibbsMean CriticalGlauber.Ising.partitionFn CriticalGlauber.Ising.weight
  simp only [interaction_torus hL]
  rw [sum_div]
  exact sum_congr rfl fun σ _ => div_mul_eq_mul_div _ _ _

theorem cube_subset_ball (n : ℕ) : cube n ⊆ ball 0 n := fun x hx => mem_ball.mpr fun i => by
  have := mem_cube.mp hx i
  rw [Pi.zero_apply, sub_zero, abs_le]
  exact this

theorem mem_cube_of_ball {n : ℕ} {x : Site} (hx : x ∈ ball 0 (n : ℤ)) : x ∈ cube n := mem_cube.mpr fun i => by
  have := mem_ball.mp hx i
  rw [Pi.zero_apply, sub_zero, abs_le] at this
  exact this

theorem coupling_le_torusMatrix (hL : 1 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (x y : Site) :
    CriticalGlauber.Ising.coupling β x y ≤ torusMatrix L (uniform β) ⟨wrap L x, wrap_mem hL x⟩ ⟨wrap L y, wrap_mem hL y⟩ := by
  unfold CriticalGlauber.Ising.coupling
  split_ifs with h
  · obtain ⟨i, hi⟩ := (adjacent_iff x y).mp h
    refine le_trans ?_ (single_le_sum (f := fun i => (if wrap L (wrap L x + unitVec i) = wrap L y then uniform β (wrap L x) i else 0) +
      if wrap L (wrap L y + unitVec i) = wrap L x then uniform β (wrap L y) i else 0)
      (fun i _ => add_nonneg (by split_ifs; exacts [hβ, le_rfl]) (by split_ifs; exacts [hβ, le_rfl])) (mem_univ i))
    simp only [wrap_wrap_add]
    rcases hi with rfl | rfl
    · rw [if_pos rfl]
      exact le_add_of_nonneg_right (by split_ifs; exacts [hβ, le_rfl])
    · rw [sub_add_cancel, if_pos (rfl : wrap L x = wrap L x)]
      exact le_add_of_nonneg_left (by split_ifs; exacts [hβ, le_rfl])
  · exact torusMatrix_nonneg (fun _ _ => hβ) _ _

/-- The pair correlations in the periodic box are at least those in a free cube. -/
theorem free_pair_le_torus (hL : 1 ≤ L) {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 2 * (R : ℤ) < L) {x y : Site} (hx : x ∈ cube R)
    (hy : y ∈ cube R) : (expect (freeMeasure β (cube R)) fun σ => siteSpin x σ * siteSpin y σ) ≤
      expect (torusMeasure L (uniform β) fun _ => 0) fun σ => spin (periodic L σ x) * spin (periodic L σ y) := by
  have h1 := expect_free β (cube R) fun ξ => spin (ξ x) * spin (ξ y)
  have h2 := CriticalGlauber.Ising.gibbsMean_pair_le_of_embedding (fun z : cube R => (⟨wrap L z, wrap_mem hL z⟩ : torusBox L))
    (fun z z' h => Subtype.ext (wrap_injOn (x₀ := 0) hR (cube_subset_ball R z.2) (cube_subset_ball R z'.2) (congrArg Subtype.val h)))
    (fun u v : cube R => CriticalGlauber.Ising.coupling β u v) (torusMatrix L (uniform β))
    (fun _ _ => CriticalGlauber.Ising.coupling_nonneg hβ _ _) (fun _ _ => CriticalGlauber.Ising.coupling_comm _ _ _)
    (torusMatrix_nonneg fun _ _ => hβ) (fun u v => coupling_le_torusMatrix hL hβ u v) ⟨x, hx⟩ ⟨y, hy⟩
  rw [expect_torus hL]
  simp only [periodic_eq hL]
  refine le_trans (le_of_eq (h1.trans ?_)) h2
  unfold CriticalGlauber.Ising.boxExpect
  congr 1
  funext σ
  simp only [CriticalGlauber.Ising.extend, hx, hy, dite_true, spin_eq]

/-! ### The law of the spins in the middle of the chart -/

theorem marginalProb_congr_values {Λ : Finset Site} (ν : Config Λ → ℝ) {P : Finset Site} {b b' : Site → Bool} (h : ∀ x ∈ P, b x = b' x) :
    marginalProb ν P b = marginalProb ν P b' := by
  unfold marginalProb
  refine sum_congr (filter_congr fun σ _ => ?_) fun _ _ => rfl
  exact forall₂_congr fun x hx => by rw [h x hx]

theorem isingMeasure_congr_couplings {S : Finset Site} {J J' : Couplings} (h : Site → ℝ) (η : Site → Bool)
    (hJ : ∀ i, ∀ z ∈ edgeBases S i, J z i = J' z i) : isingMeasure S J h η = isingMeasure S J' h η := by
  have hE : ∀ σ : Config S, isingEnergy S J h η σ = isingEnergy S J' h η σ := fun σ => by
    unfold isingEnergy
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun z hz => by rw [hJ i z hz]
  funext σ
  unfold isingMeasure isingWeight
  simp only [hE]

theorem torus_marginal_le (hL : 1 ≤ L) {β K : ℝ} (hβ : 0 ≤ β) {n ℓ : ℕ} (hn : 2 * ((n : ℤ) + 1) < L) (hℓ : 1 ≤ ℓ) {P : Finset Site}
    (hPL : P ⊆ torusBox L) (hdiam : ∀ x ∈ P, ∀ y ∈ P, supDist x y ≤ ℓ) (hfar : ∀ x ∈ P, ∀ i, |x i| + ℓ ≤ n + 1)
    (hK : DecouplingUpTo β 1 1 ℓ K) (b : Site → Bool) :
    marginalProb (torusMeasure L (uniform β) fun _ => 0) P b ≤ Real.exp K * marginalProb (freeMeasure β (cube (n + 1))) P b := by
  classical
  set μ := torusMeasure L (uniform β) fun _ => 0 with hμdef
  have hμ : ∀ σ, 0 < μ σ := torusMeasure_pos _ _
  set σ : Config (torusBox L) := fun x => b x with hσ
  set S := cube (n + 1) with hS
  set ν := freeMeasure β S with hν
  have hνpos : ∀ θ, 0 < ν θ := freeMeasure_pos β S
  have hIb : cube n ⊆ ball 0 (n : ℤ) := cube_subset_ball n
  have hball : ∀ z ∈ ball 0 ((n : ℤ) + 1), z ∈ S := fun z hz => mem_cube_of_ball (by exact_mod_cast hz)
  have hIS : cube n ⊆ S := fun z hz => hball z (ball_mono (by omega) (hIb hz))
  have hSI : S ∩ cube n = cube n := inter_eq_right.mpr hIS
  have hPI : P ⊆ cube n := fun x hx => mem_cube.mpr fun i => by
    have h1 := hfar x hx i
    have h2 := abs_le.mp (by omega : |x i| ≤ n)
    exact h2
  have hPA : P ⊆ (cube n).image (wrap L) := fun x hx => mem_image.mpr ⟨x, hPI hx, wrap_of_mem (hPL hx)⟩
  have hfilter : ((cube n).filter fun z => wrap L z ∈ P) = P := by
    ext z
    rw [mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨hPI h, by rwa [wrap_of_mem (hPL h)]⟩⟩
    have h1 : z = wrap L z := wrap_injOn (L := L) (x₀ := 0) (m := n) (by omega) (hIb h.1) (hIb (hPI h.2)) (wrap_wrap z).symm
    rw [h1]
    exact h.2
  have key : ∀ τ : Config (torusBox L), condMass μ ((cube n).image (wrap L)) τ P σ ≤ Real.exp K * marginalProb ν P b := by
    intro τ
    set t : Config S := fun z => periodic L τ z with ht
    have hbound : isingMeasure (cube n) (fun x => uniform β (wrap L x)) (fun _ => 0) (periodic L τ) =
        isingMeasure (cube n) (inside β S) (fun _ => 0) (extend t fun _ => true) := by
      have h1 : ∀ i, ∀ z ∈ edgeBases (cube n) i, z ∈ S ∧ z + unitVec i ∈ S := fun i z hz =>
        ⟨hball z (edgeBases_subset_ball hIb i hz), hball _ (step_mem_ball hIb hz)⟩
      rw [isingMeasure_congr_couplings (J' := inside β S) (fun _ => 0) (periodic L τ) fun i z hz => by
        simp only [inside, h1 i z hz, and_self, if_true, uniform]]
      refine isingMeasure_congr_boundary _ _ fun i z hz => ⟨fun _ => ?_, fun _ => ?_⟩
      · simp only [extend, (h1 i z hz).1, dite_true, ht]
      · simp only [extend, (h1 i z hz).2, dite_true, ht]
    have hmass : condMass μ ((cube n).image (wrap L)) τ P σ =
        jointProb ν P (S \ cube n) b (periodic L τ) / marginalProb ν (S \ cube n) (periodic L τ) := by
      rw [hμdef, condMass_chart hL hIb hn (uniform β) (fun _ => 0) τ σ hPA, hfilter,
        marginalProb_congr_values _ (b' := b) fun x hx => by rw [periodic_of_mem hL σ ⟨x, hPL hx⟩], hbound,
        marginalProb_congr_set hSI.symm, ← h4_marginalProb_cond (cube n) (inside β S) (fun _ => 0) (fun _ => true) t P hPI]
      exact marginalProb_cond_eq ν t _ _ fun x _ => rfl
    have hdisj : Disjoint P (S \ cube n) := disjoint_sdiff.mono_left hPI
    have hj := jointProb_pos hνpos hdisj b (periodic L τ)
    have hl := hK S (inside β S) (fun _ => 0) (fun _ => true)
      (fun x i => by unfold inside; split_ifs; exacts [⟨hβ, le_rfl⟩, ⟨le_rfl, hβ⟩]) P (S \ cube n) (hPI.trans hIS) sdiff_subset ℓ
      (by exact_mod_cast hℓ) le_rfl (fun x hx y hy => by rw [one_mul]; exact_mod_cast hdiam x hx y hy) (fun x hx y hy => ?_)
      b (periodic L τ) hj
    · have p₁ := marginalProb_pos hνpos P b
      have p₂ := marginalProb_pos hνpos (S \ cube n) (periodic L τ)
      have hpos := div_pos hj (mul_pos p₁ p₂)
      change |Real.log (jointProb ν P (S \ cube n) b (periodic L τ) / (marginalProb ν P b * marginalProb ν (S \ cube n) (periodic L τ)))| ≤ K at hl
      rw [abs_le, Real.log_le_iff_le_exp hpos] at hl
      rw [hmass, div_le_iff₀ p₂]
      have := (div_le_iff₀ (mul_pos p₁ p₂)).mp hl.2
      linarith
    · rw [one_mul]
      obtain ⟨_, hyI⟩ := mem_sdiff.mp hy
      rw [mem_cube] at hyI
      push Not at hyI
      obtain ⟨i, hi⟩ := hyI
      have h2 := hfar x hx i
      have h6 : ℓ - 1 < supDist x y := lt_supDist_iff.mpr ⟨i, by
        have h3 := le_abs_self (x i)
        have h4 := neg_abs_le (x i)
        by_cases h5 : -(n : ℤ) ≤ y i
        · exact lt_abs.mpr (.inr (by have := hi h5; omega))
        · exact lt_abs.mpr (.inl (by omega))⟩
      exact_mod_cast (by omega : ℓ ≤ supDist x y)
  have h1 : marginalProb μ P b = mass μ P σ := rfl
  have h2 := mass_eq_average hμ (S := ∅) (P := P) (I := (cube n).image (wrap L)) (disjoint_empty_left _) σ
  rw [empty_union, show agree ∅ σ = univ from ext fun τ => by simp [mem_agree]] at h2
  rw [h1, h2]
  refine (sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (key τ) (hμ τ).le).trans (le_of_eq ?_)
  rw [← sum_mul, torusMeasure_sum, one_mul]

/-- The mean of a function of the spins in `P`, from the probabilities of the assignments. -/
theorem expect_eq_sum_marginal {Λ P : Finset Site} (hP : P ⊆ Λ) (ν : Config Λ → ℝ) {F : (Site → Bool) → ℝ}
    (hF : _root_.DependsOn F (P : Set Site)) : (expect ν fun σ => F (extend σ fun _ => true)) =
      ∑ p : Config P, marginalProb ν P (extend p fun _ => true) * F (extend p fun _ => true) := by
  classical
  unfold expect marginalProb
  simp only [sum_mul, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  have hext : ∀ (p : Config P) (x : Site) (hx : x ∈ P), extend p (fun _ => true) x = p ⟨x, hx⟩ := fun p x hx => dif_pos hx
  rw [sum_eq_single fun x : P => σ ⟨x, hP x.2⟩]
  · have hyes : ∀ x : Λ, (x : Site) ∈ P → σ x = extend (fun y : P => σ ⟨y, hP y.2⟩) (fun _ => true) x := fun x hx =>
      (hext (fun y : P => σ ⟨y, hP y.2⟩) x hx).symm
    rw [if_pos hyes]
    congr 1
    refine hF fun x hx => ?_
    rw [hext _ x hx]
    exact dif_pos (hP hx)
  · intro p _ hp
    rw [if_neg, zero_mul]
    refine fun h => hp (funext fun x => ?_)
    rw [← hext p x x.2]
    exact (h ⟨x, hP x.2⟩ x.2).symm
  · exact fun h => absurd (mem_univ _) h

theorem expect_le_of_marginal {Λ₁ Λ₂ P : Finset Site} (h₁ : P ⊆ Λ₁) (h₂ : P ⊆ Λ₂) (ν₁ : Config Λ₁ → ℝ) (ν₂ : Config Λ₂ → ℝ) {c : ℝ}
    (h : ∀ b, marginalProb ν₁ P b ≤ c * marginalProb ν₂ P b) {F : (Site → Bool) → ℝ} (hF : _root_.DependsOn F (P : Set Site))
    (hF0 : ∀ ξ, 0 ≤ F ξ) : (expect ν₁ fun σ => F (extend σ fun _ => true)) ≤ c * expect ν₂ fun σ => F (extend σ fun _ => true) := by
  rw [expect_eq_sum_marginal h₁ ν₁ hF, expect_eq_sum_marginal h₂ ν₂ hF, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (hF0 _)

end CriticalGlauber
