-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import CriticalGlauber.Proofs.TwoBlock
public import CriticalGlauber.Proofs.SmallVolume
public import CriticalGlauber.Proofs.BlockComparison
public import CriticalGlauber.Gap.Detect

/-!
# An upper bound for the spectral gap from two correlated observables (Section 4)

A positive law `μ` on the configurations of `Λ`, a neighbour relation `adj` with at most six neighbours for each site, a
proper colouring with `q` colours, and a height function `r` that changes by at most one along an edge.  If the centred
observables `U` and `V` live at heights `≤ 0` and `> n` and have correlation at least `c`, the gap `γ` satisfies
`c ≤ 2 exp (-2 k √(γ / (36 + γ)))` for every `k` with `2 q k ≤ n`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

/-- The Markov property at single sites: the conditional law of the spin at `x` depends only on its neighbours. -/
def LocalAt {Λ : Finset Site} (μ : Config Λ → ℝ) (adj : Site → Site → Prop) : Prop :=
  ∀ (x : Λ) (σ τ : Config Λ), (∀ y : Λ, adj x y → σ y = τ y) → ∀ s : Bool,
    μ (Function.update σ x s) * (μ (Function.update τ x true) + μ (Function.update τ x false)) =
      μ (Function.update τ x s) * (μ (Function.update σ x true) + μ (Function.update σ x false))

/-! ### Locality of the single-site means, and the light cone -/

section Local

variable {Λ : Finset Site}

/-- `f` depends only on the spins at the sites of `Λ` with the property `S`. -/
def DependsOnly (S : Λ → Prop) (f : Config Λ → ℝ) : Prop :=
  ∀ σ τ : Config Λ, (∀ x, S x → σ x = τ x) → f σ = f τ

theorem DependsOnly.mono {S T : Λ → Prop} {f : Config Λ → ℝ} (h : DependsOnly S f) (hST : ∀ x, S x → T x) :
    DependsOnly T f := fun σ τ hστ => h σ τ fun x hx => hστ x (hST x hx)

/-- The mean given the spins off `x`, as a linear operator. -/
noncomputable def siteMean (μ : Config Λ → ℝ) (x : Λ) : Module.End ℝ (Config Λ → ℝ) where
  toFun f := h2_proj μ {(x : Site)} f
  map_add' f g := by
    funext σ
    simp [h2_proj, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [h2_proj, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring

theorem siteMean_apply (μ : Config Λ → ℝ) (x : Λ) (f : Config Λ → ℝ) (σ : Config Λ) :
    siteMean μ x f σ =
      (μ (Function.update σ x true) * f (Function.update σ x true) +
        μ (Function.update σ x false) * f (Function.update σ x false)) /
        (μ (Function.update σ x true) + μ (Function.update σ x false)) :=
  h5_expect_condMeasure_single μ x σ f

theorem siteMean_eq_self {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {x : Λ} {S : Λ → Prop} {f : Config Λ → ℝ}
    (hf : DependsOnly S f) (hx : ¬ S x) : siteMean μ x f = f := by
  funext σ
  have h : ∀ s, f (Function.update σ x s) = f σ := fun s =>
    hf _ _ fun y hy => Function.update_of_ne (by rintro rfl; exact hx hy) _ _
  have h1 := hμ (Function.update σ x true)
  have h2 := hμ (Function.update σ x false)
  rw [siteMean_apply, h, h, ← add_mul, mul_div_assoc, mul_div_cancel₀ _ (by positivity)]

theorem siteMean_dependsOnly_ne (μ : Config Λ → ℝ) (x : Λ) (f : Config Λ → ℝ) :
    DependsOnly (fun y => y ≠ x) (siteMean μ x f) := by
  intro σ τ h
  have e : ∀ s, Function.update σ x s = Function.update τ x s := by
    intro s
    funext y
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [Function.update_of_ne hy, h y hy]
  simp only [siteMean_apply, e]

theorem siteMean_idem {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (x : Λ) (f : Config Λ → ℝ) :
    siteMean μ x (siteMean μ x f) = siteMean μ x f :=
  siteMean_eq_self hμ (siteMean_dependsOnly_ne μ x f) (by simp)

theorem siteMean_symm {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (x : Λ) (f g : Config Λ → ℝ) :
    (expect μ fun σ => siteMean μ x f σ * g σ) = expect μ fun σ => f σ * siteMean μ x g σ := by
  have h1 := h2_orth μ hμ {(x : Site)} f _ (h2_proj_dependsOn μ {(x : Site)} g)
  have h2 := h2_orth μ hμ {(x : Site)} g _ (h2_proj_dependsOn μ {(x : Site)} f)
  have e1 : (expect μ fun σ => f σ * siteMean μ x g σ) -
      expect μ (fun σ => siteMean μ x f σ * siteMean μ x g σ) = 0 := by
    rw [← h1]
    unfold expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by simp only [siteMean, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have e2 : (expect μ fun σ => siteMean μ x f σ * g σ) -
      expect μ (fun σ => siteMean μ x f σ * siteMean μ x g σ) = 0 := by
    rw [← h2]
    unfold expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun σ _ => by simp only [siteMean, LinearMap.coe_mk, AddHom.coe_mk]; ring
  linarith

/-- The weights of the two values of the spin at `x` depend only on the neighbours of `x`. -/
theorem gu_weight_local {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {adj : Site → Site → Prop} (hlocal : LocalAt μ adj)
    (x : Λ) {σ τ : Config Λ} (h : ∀ y : Λ, adj x y → σ y = τ y) (s : Bool) :
    μ (Function.update σ x s) / (μ (Function.update σ x true) + μ (Function.update σ x false)) =
      μ (Function.update τ x s) / (μ (Function.update τ x true) + μ (Function.update τ x false)) := by
  rw [div_eq_div_iff (add_pos (hμ _) (hμ _)).ne' (add_pos (hμ _) (hμ _)).ne']
  exact hlocal x σ τ h s

theorem siteMean_apply' (μ : Config Λ → ℝ) (x : Λ) (f : Config Λ → ℝ) (σ : Config Λ) :
    siteMean μ x f σ =
      μ (Function.update σ x true) / (μ (Function.update σ x true) + μ (Function.update σ x false)) *
          f (Function.update σ x true) +
        μ (Function.update σ x false) / (μ (Function.update σ x true) + μ (Function.update σ x false)) *
          f (Function.update σ x false) := by
  rw [siteMean_apply]
  ring

theorem siteMean_dependsOnly {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {adj : Site → Site → Prop}
    (hlocal : LocalAt μ adj) (x : Λ) {S : Λ → Prop} {f : Config Λ → ℝ} (hf : DependsOnly S f) :
    DependsOnly (fun y => S y ∨ adj x y) (siteMean μ x f) := by
  intro σ τ h
  have h1 := gu_weight_local hμ hlocal x (fun y hy => h y (Or.inr hy))
  have h2 : ∀ s, f (Function.update σ x s) = f (Function.update τ x s) := by
    intro s
    refine hf _ _ fun y hy => ?_
    rcases eq_or_ne y x with rfl | hne
    · simp
    · rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact h y (Or.inl hy)
  rw [siteMean_apply', siteMean_apply', h1, h1, h2, h2]

theorem siteMean_comm {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {adj : Site → Site → Prop}
    (hsymm : ∀ x y, adj x y → adj y x) (hlocal : LocalAt μ adj) (x y : Λ) (hxy : ¬ adj x y) (f : Config Λ → ℝ) :
    siteMean μ x (siteMean μ y f) = siteMean μ y (siteMean μ x f) := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  have hx : ∀ (σ : Config Λ) (t s : Bool), μ (Function.update (Function.update σ y t) x s) /
      (μ (Function.update (Function.update σ y t) x true) + μ (Function.update (Function.update σ y t) x false)) =
      μ (Function.update σ x s) / (μ (Function.update σ x true) + μ (Function.update σ x false)) := fun σ t s =>
    gu_weight_local hμ hlocal x (fun z hz => Function.update_of_ne (by rintro rfl; exact hxy hz) _ _) s
  have hy : ∀ (σ : Config Λ) (t s : Bool), μ (Function.update (Function.update σ x t) y s) /
      (μ (Function.update (Function.update σ x t) y true) + μ (Function.update (Function.update σ x t) y false)) =
      μ (Function.update σ y s) / (μ (Function.update σ y true) + μ (Function.update σ y false)) := fun σ t s =>
    gu_weight_local hμ hlocal y (fun z hz => Function.update_of_ne (by rintro rfl; exact hxy (hsymm _ _ hz)) _ _) s
  funext σ
  simp only [siteMean_apply', hx, hy]
  simp only [Function.update_comm hne]
  ring

/-- `W` moves supports down by at most `m` in the height `r`, and observables at heights `≤ 0` do not feel it. -/
def LightCone (μ : Config Λ → ℝ) (r : Site → ℤ) (m : ℕ) (W : Module.End ℝ (Config Λ → ℝ)) : Prop :=
  ∀ a : ℤ, m ≤ a → ∀ H : Config Λ → ℝ, DependsOnly (fun x => a < r x) H →
    DependsOnly (fun x => a - m < r x) (W H) ∧
      ∀ U : Config Λ → ℝ, DependsOnly (fun x => r x ≤ 0) U →
        (expect μ fun σ => U σ * W H σ) = expect μ fun σ => U σ * H σ

theorem LightCone.one (μ : Config Λ → ℝ) (r : Site → ℤ) : LightCone μ r 0 1 := by
  intro a _ H hH
  refine ⟨hH.mono fun x hx => by simpa using hx, fun U _ => rfl⟩

theorem LightCone.mul {μ : Config Λ → ℝ} {r : Site → ℤ} {m m' : ℕ} {W W' : Module.End ℝ (Config Λ → ℝ)}
    (h : LightCone μ r m W) (h' : LightCone μ r m' W') : LightCone μ r (m + m') (W * W') := by
  intro a ha H hH
  push_cast at ha
  obtain ⟨h1, h2⟩ := h' a (by omega) H hH
  obtain ⟨h3, h4⟩ := h (a - m') (by omega) (W' H) h1
  refine ⟨h3.mono fun x hx => by push_cast; omega, fun U hU => ?_⟩
  exact (h4 U hU).trans (h2 U hU)

theorem LightCone.pow {μ : Config Λ → ℝ} {r : Site → ℤ} {m : ℕ} {W : Module.End ℝ (Config Λ → ℝ)}
    (h : LightCone μ r m W) (j : ℕ) : LightCone μ r (m * j) (W ^ j) := by
  induction j with
  | zero => simpa using LightCone.one μ r
  | succ j ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul h

/-- The sites of one colour form one layer of the light cone. -/
theorem lightCone_layer {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {adj : Site → Site → Prop} (hlocal : LocalAt μ adj)
    {q : ℕ} (colour : Site → Fin q) (hcolour : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → colour x ≠ colour y)
    (r : Site → ℤ) (hr : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → |r x - r y| ≤ 1) (i : Fin q) (l : List Λ)
    (hl : ∀ x ∈ l, colour x = i) : LightCone μ r 1 (l.map (siteMean μ)).prod := by
  intro a ha H hH
  have key : DependsOnly (fun x : Λ => a < r x ∨ (colour x ≠ i ∧ a - 1 < r x)) ((l.map (siteMean μ)).prod H) ∧
      ∀ U : Config Λ → ℝ, DependsOnly (fun x => r x ≤ 0) U →
        (expect μ fun σ => U σ * (l.map (siteMean μ)).prod H σ) = expect μ fun σ => U σ * H σ := by
    induction l with
    | nil => exact ⟨hH.mono fun x hx => Or.inl hx, fun U _ => rfl⟩
    | cons x l ih =>
      obtain ⟨h1, h2⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      have hx := hl x List.mem_cons_self
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      by_cases hxa : a < r x
      · constructor
        · refine (siteMean_dependsOnly hμ hlocal x h1).mono fun y hy => ?_
          rcases hy with hy | hy
          · exact hy
          · have h3 := hcolour x x.2 y y.2 hy
            have h4 := abs_le.1 (hr x x.2 y y.2 hy)
            exact Or.inr ⟨fun h => h3 (hx.trans h.symm), by omega⟩
        · intro U hU
          rw [← siteMean_symm hμ, siteMean_eq_self hμ hU (by push_cast at ha; omega)]
          exact h2 U hU
      · have h3 : ¬ (a < r x ∨ (colour x ≠ i ∧ a - 1 < r x)) := by
          rintro (h | h)
          · exact hxa h
          · exact h.1 hx
        rw [siteMean_eq_self hμ h1 h3]
        exact ⟨h1, h2⟩
  refine ⟨key.1.mono fun x hx => ?_, key.2⟩
  push_cast
  rcases hx with hx | hx
  · omega
  · exact hx.2

/-- One layer for each colour of a list. -/
theorem lightCone_layers {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) {adj : Site → Site → Prop} (hlocal : LocalAt μ adj)
    {q : ℕ} (colour : Site → Fin q) (hcolour : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → colour x ≠ colour y)
    (r : Site → ℤ) (hr : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → |r x - r y| ≤ 1) (sites : Fin q → List Λ)
    (hsites : ∀ i, ∀ x ∈ sites i, colour x = i) (cs : List (Fin q)) :
    LightCone μ r cs.length ((cs.flatMap sites).map (siteMean μ)).prod := by
  induction cs with
  | nil => simpa using LightCone.one μ r
  | cons i cs ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, List.length_cons, add_comm]
    exact (lightCone_layer hμ hlocal colour hcolour r hr i (sites i) (hsites i)).mul ih

/-! ### The functions as vectors of a Euclidean space -/

/-- The map `f ↦ √μ f` from the functions with the scalar product of `L²(μ)` to the Euclidean space. -/
noncomputable def toEuclid (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) :
    (Config Λ → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Config Λ) where
  toFun f := WithLp.toLp 2 fun σ => √(μ σ) * f σ
  invFun v σ := (√(μ σ))⁻¹ * v σ
  map_add' f g := by
    ext σ
    simp [mul_add]
  map_smul' c f := by
    ext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, PiLp.smul_apply]
    ring
  left_inv f := by
    funext σ
    have h := (Real.sqrt_pos.2 (hμ σ)).ne'
    simp [h]
  right_inv v := by
    ext σ
    have h := (Real.sqrt_pos.2 (hμ σ)).ne'
    simp [h]

theorem inner_toEuclid (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (f g : Config Λ → ℝ) :
    inner ℝ (toEuclid μ hμ f) (toEuclid μ hμ g) = expect μ fun σ => f σ * g σ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := Real.mul_self_sqrt (hμ σ).le
  simp only [toEuclid, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
  linear_combination (f σ * g σ) * h

theorem norm_toEuclid (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (f : Config Λ → ℝ) :
    ‖toEuclid μ hμ f‖ = √(expect μ fun σ => f σ ^ 2) := by
  rw [norm_eq_sqrt_real_inner, inner_toEuclid]
  simp only [sq]

theorem prod_toEuclid (μ : Config Λ → ℝ) (hμ : ∀ σ, 0 < μ σ) (l : List Λ) (f : Config Λ → ℝ) :
    (l.map fun x => (toEuclid μ hμ).conj (siteMean μ x)).prod (toEuclid μ hμ f) =
      toEuclid μ hμ ((l.map (siteMean μ)).prod f) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- The Poincaré inequality with the spectral gap, for a function with mean zero. -/
theorem gu_poincare {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (f : Config Λ → ℝ) (hf : expect μ f = 0) :
    (spectralGap μ * expect μ fun σ => f σ ^ 2) ≤ ∑ x : Λ, expect μ fun σ => (f σ - siteMean μ x f σ) ^ 2 := by
  have h := h6_gap_poincare μ (fun σ => (hμ σ).le) _ le_rfl f
  have hv : variance μ f = expect μ fun σ => f σ ^ 2 := by simp [variance, hf]
  have hd : dirichletForm μ f = ∑ x : Λ, expect μ fun σ => (f σ - siteMean μ x f σ) ^ 2 := by
    unfold dirichletForm
    rw [← Finset.sum_coe_sort Λ]
    exact Finset.sum_congr rfl fun x _ => h2_expect_condVar μ hμ {(x : Site)} f
  rwa [hv, hd] at h

theorem gu_gap_nonneg {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) : 0 ≤ spectralGap μ :=
  Real.iInf_nonneg fun f => div_nonneg (h6_dirichletForm_nonneg μ (fun σ => (hμ σ).le) f.1)
    (h6_variance_nonneg μ (fun σ => (hμ σ).le) f.1)

/-- The correlation of `U` and `V` is at most `2 exp (-2 k √d) ‖U‖ ‖V‖` with `d = γ / (36 + γ)`. -/
theorem gu_correlation {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ)
    (adj : Site → Site → Prop) [DecidableRel adj] (hsymm : ∀ x y, adj x y → adj y x)
    (hlocal : LocalAt μ adj) (hdeg : ∀ x ∈ Λ, (Λ.filter (adj x)).card ≤ 6)
    {q : ℕ} (colour : Site → Fin q) (hcolour : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → colour x ≠ colour y)
    (r : Site → ℤ) (hr : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → |r x - r y| ≤ 1) (n : ℕ)
    {U V : Config Λ → ℝ} (hU : DependsOnly (fun x => r x ≤ 0) U) (hV : DependsOnly (fun x => (n : ℤ) < r x) V)
    (hU0 : expect μ U = 0) (hV0 : expect μ V = 0) (k : ℕ) (hk : 2 * q * k ≤ n) :
    |expect μ fun σ => U σ * V σ| ≤ 2 * Real.exp (-(2 * k * √(spectralGap μ / (36 + spectralGap μ)))) *
      (√(expect μ fun σ => U σ ^ 2) * √(expect μ fun σ => V σ ^ 2)) := by
  set Φ := toEuclid μ hμ with hΦ
  set sites : Fin q → List Λ := fun i => (univ.filter fun x : Λ => colour x = i).toList with hsites
  have hmem : ∀ i x, x ∈ sites i ↔ colour x = i := fun i x => by simp [hsites]
  set l : List Λ := (List.finRange q).flatMap sites with hl
  have hall : ∀ x, x ∈ l := fun x => List.mem_flatMap.2 ⟨colour x, List.mem_finRange _, (hmem _ _).2 rfl⟩
  have hnodup : l.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => Finset.nodup_toList _, ?_⟩
    refine (List.nodup_finRange q).imp fun {i j} hij => ?_
    exact List.disjoint_left.2 fun x hx hx' => hij (((hmem i x).1 hx).symm.trans ((hmem j x).1 hx'))
  have hcone1 : LightCone μ r q (l.map (siteMean μ)).prod := by
    have h := lightCone_layers hμ hlocal colour hcolour r hr sites (fun i x hx => (hmem i x).1 hx) (List.finRange q)
    rwa [List.length_finRange] at h
  have hcone2 : LightCone μ r q (l.reverse.map (siteMean μ)).prod := by
    have h := lightCone_layers hμ hlocal colour hcolour r hr (fun i => (sites i).reverse)
      (fun i x hx => (hmem i x).1 (List.mem_reverse.1 hx)) (List.finRange q).reverse
    rw [List.length_reverse, List.length_finRange] at h
    rw [hl, List.reverse_flatMap]
    exact h
  set Q := (l.reverse.map (siteMean μ)).prod * (l.map (siteMean μ)).prod with hQ
  have hpow : ∀ (j : ℕ) (f : Config Λ → ℝ), (((l.reverse.map fun x => Φ.conj (siteMean μ x)).prod *
      (l.map fun x => Φ.conj (siteMean μ x)).prod) ^ j) (Φ f) = Φ ((Q ^ j) f) := by
    intro j f
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, ih, Module.End.mul_apply, prod_toEuclid, prod_toEuclid]
      rfl
  have happ : ∀ x f, Φ.conj (siteMean μ x) (Φ f) = Φ (siteMean μ x f) := fun x f => by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  have hone : ∀ f, inner ℝ (Φ fun _ => 1) (Φ f) = expect μ f := fun f => by
    rw [hΦ, inner_toEuclid]
    simp
  have key := gu_abstract (fun x => Φ.conj (siteMean μ x)) ?_ ?_ (fun x y : Λ => adj x y) (fun x y => hsymm x y) ?_ ?_ l
    hnodup hall (Φ fun _ => 1) ?_ (gu_gap_nonneg hμ) ?_ (U := Φ U) (V := Φ V) ((hone U).trans hU0)
    ((hone V).trans hV0) k ?_
  · rwa [hΦ, inner_toEuclid, norm_toEuclid, norm_toEuclid] at key
  · intro x f g
    obtain ⟨f, rfl⟩ := Φ.surjective f
    obtain ⟨g, rfl⟩ := Φ.surjective g
    rw [happ, happ, hΦ, inner_toEuclid, inner_toEuclid]
    exact siteMean_symm hμ x f g
  · intro x f
    obtain ⟨f, rfl⟩ := Φ.surjective f
    rw [happ, happ, siteMean_idem hμ]
  · intro x y hxy f
    obtain ⟨f, rfl⟩ := Φ.surjective f
    rw [happ, happ, happ, happ, siteMean_comm hμ hsymm hlocal x y hxy]
  · intro x
    refine le_trans ?_ (hdeg x x.2)
    refine Finset.card_le_card_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
    exact ⟨y.2, hy⟩
  · intro x
    rw [happ, siteMean_eq_self hμ (S := fun _ => False) (fun _ _ _ => rfl) id]
  · intro f hf
    obtain ⟨f, rfl⟩ := Φ.surjective f
    rw [hone] at hf
    have h := gu_poincare hμ f hf
    have hsq : ∀ g : Config Λ → ℝ, ‖Φ g‖ ^ 2 = expect μ fun σ => g σ ^ 2 := fun g => by
      rw [hΦ, norm_toEuclid, Real.sq_sqrt (h2_expect_sq_nonneg μ (fun σ => (hμ σ).le) g)]
    simp_rw [happ, ← map_sub, hsq]
    exact h
  · intro j hj
    rw [hpow, hΦ, inner_toEuclid, inner_toEuclid]
    refine ((hcone2.mul hcone1).pow j n ?_ V hV).2 U hU
    have h : (q + q) * j ≤ n := le_trans (by rw [← two_mul]; exact Nat.mul_le_mul_left _ hj) hk
    exact_mod_cast h

end Local

/-- An upper bound for the correlation `c` of two separated observables `U` and `V` by the spectral gap (Lemmas 4.3 and
4.4 of the paper with the Chebyshev polynomial).  The law `μ` has positive weights and the Markov property for the
relation `adj` of degree at most 6, `colour` is a proper colouring with `q` colours, and the height `r` changes by at
most one between neighbours.  `U` depends on sites of height at most `0`, `V` on sites of height more than `n`, both have
mean zero, and `2 q k ≤ n`. -/
theorem gap_upper {Λ : Finset Site} {μ : Config Λ → ℝ} (hμ : ∀ σ, 0 < μ σ) (hμ1 : ∑ σ, μ σ = 1)
    (adj : Site → Site → Prop) [DecidableRel adj] (hsymm : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (hlocal : LocalAt μ adj) (hdeg : ∀ x ∈ Λ, (Λ.filter (adj x)).card ≤ 6)
    {q : ℕ} (colour : Site → Fin q) (hcolour : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → colour x ≠ colour y)
    (r : Site → ℤ) (hr : ∀ x ∈ Λ, ∀ y ∈ Λ, adj x y → |r x - r y| ≤ 1) (n : ℕ)
    {A B : Finset Site} (hA : ∀ x ∈ A, r x ≤ 0) (hB : ∀ x ∈ B, (n : ℤ) < r x)
    {U V : Config Λ → ℝ} (hU : DependsOn A U) (hV : DependsOn B V)
    (hU0 : expect μ U = 0) (hV0 : expect μ V = 0) {c : ℝ} (hc : 0 < c)
    (hUV : 0 < expect μ fun σ => U σ * V σ)
    (hcorr : c * (√(expect μ fun σ => U σ ^ 2) * √(expect μ fun σ => V σ ^ 2)) ≤ expect μ fun σ => U σ * V σ)
    (k : ℕ) (hk : 2 * q * k ≤ n) :
    c ≤ 2 * Real.exp (-(2 * k * √(spectralGap μ / (36 + spectralGap μ)))) := by
  have hU' : DependsOnly (fun x => r x ≤ 0) U := fun σ τ h => hU σ τ fun x hx => h x (hA x hx)
  have hV' : DependsOnly (fun x => (n : ℤ) < r x) V := fun σ τ h => hV σ τ fun x hx => h x (hB x hx)
  have key := gu_correlation hμ adj hsymm hlocal hdeg colour hcolour r hr n hU' hV' hU0 hV0 k hk
  have hle := hcorr.trans ((le_abs_self _).trans key)
  have hN : 0 < √(expect μ fun σ => U σ ^ 2) * √(expect μ fun σ => V σ ^ 2) := by
    refine lt_of_le_of_ne (by positivity) fun h => ?_
    rw [← h, mul_zero] at key
    exact absurd (abs_nonpos_iff.1 key) hUV.ne'
  exact le_of_mul_le_mul_right hle hN

end CriticalGlauber
