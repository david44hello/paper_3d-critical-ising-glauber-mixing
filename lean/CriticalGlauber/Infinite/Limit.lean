-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Infinite.CubeSemigroup

/-!
# The limit of the dynamics in the cubes `Q_n`

* `exists_dependsOn_near`: the functions of finitely many spins are dense in the continuous functions.
* `exists_evolution_near`: for a continuous function the evolutions in the cubes `Q_n` form a Cauchy sequence, uniformly
  in bounded times.  The limit is `limitEvolution β t F`.
* `latticeDynamics_eq_limitEvolution`: `latticeDynamics β t F` is this limit.
* `limitEvolution_add`: the semigroup law.
* `limitEvolution_eq_integral`, `hasDerivWithinAt_limitEvolution`: for a function `F` of the spins in the finite set
  `S`, `P_t F = F + ∫_0^t P_s L F ds` with `L F = ∑ x ∈ S, (E_x F - F)`, in the space of the continuous functions.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

/-! ### Functions of finitely many spins -/

/-- A function of finitely many spins is continuous. -/
theorem continuous_of_dependsOn {S : Finset Site} {F : (Site → Bool) → ℝ} (hF : _root_.DependsOn F (S : Set Site)) :
    Continuous F := by
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hF
  exact continuous_of_discreteTopology.comp (continuous_pi fun x => continuous_apply (x : Site))

/-- The algebra of the functions of finitely many spins. -/
def localAlgebra : Subalgebra ℝ Observable where
  carrier := {G | ∃ S : Finset Site, _root_.DependsOn (G : (Site → Bool) → ℝ) (S : Set Site)}
  mul_mem' := by
    classical
    rintro G H ⟨S, hS⟩ ⟨S', hS'⟩
    refine ⟨S ∪ S', fun ξ ζ hξ => ?_⟩
    rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, hS fun x hx => hξ x (Finset.mem_union_left S' hx),
      hS' fun x hx => hξ x (Finset.mem_union_right S hx)]
  add_mem' := by
    classical
    rintro G H ⟨S, hS⟩ ⟨S', hS'⟩
    refine ⟨S ∪ S', fun ξ ζ hξ => ?_⟩
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hS fun x hx => hξ x (Finset.mem_union_left S' hx),
      hS' fun x hx => hξ x (Finset.mem_union_right S hx)]
  algebraMap_mem' c := ⟨∅, fun _ _ _ => rfl⟩

theorem localAlgebra_separatesPoints : localAlgebra.SeparatesPoints := by
  intro ξ ζ hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  refine ⟨_, ⟨⟨fun σ => spin (σ x), continuous_spin.comp (continuous_apply x)⟩, ⟨{x}, fun σ τ hσ => ?_⟩, rfl⟩, ?_⟩
  · exact congrArg spin (hσ x (by simp))
  · change spin (ξ x) ≠ spin (ζ x)
    revert hx
    cases ξ x <;> cases ζ x <;> norm_num [spin]

/-- **The functions of finitely many spins are dense in the continuous functions.** -/
theorem exists_dependsOn_near (F : Observable) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset Site) (G : Observable), _root_.DependsOn (G : (Site → Bool) → ℝ) (S : Set Site) ∧ ‖F - G‖ < ε := by
  have hF : F ∈ localAlgebra.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ localAlgebra_separatesPoints]
    exact Algebra.mem_top
  obtain ⟨G, ⟨S, hS⟩, hG⟩ := Metric.mem_closure_iff.1 hF ε hε
  exact ⟨S, G, hS, by rwa [dist_eq_norm] at hG⟩

/-- Every finite set of sites lies in the cubes `Q_n` with large `n`. -/
theorem exists_subset_cube (S : Finset Site) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → S ⊆ cube n := by
  refine ⟨S.sup fun x => supDist x 0, fun n hn x hx => ?_⟩
  have h1 : supDist x 0 ≤ n := (Finset.le_sup (f := fun y => supDist y 0) hx).trans hn
  unfold cube
  rw [Fintype.mem_piFinset]
  intro i
  have h2 : (x i - (0 : Site) i).natAbs ≤ n :=
    (Finset.le_sup (f := fun j : Fin 3 => (x j - (0 : Site) j).natAbs) (Finset.mem_univ i)).trans h1
  rw [Pi.zero_apply, sub_zero] at h2
  rw [Finset.mem_Icc]
  omega

/-! ### The limit -/

/-- For every continuous function the evolutions in the cubes form a Cauchy sequence, uniformly in bounded times. -/
theorem exists_evolution_near (β : ℝ) (F : Observable) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n m : ℕ, n₀ ≤ n → n ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ‖evolution β (cube m) t F - evolution β (cube n) t F‖ ≤ ε := by
  obtain ⟨S, G, hS, hFG⟩ := exists_dependsOn_near F (show 0 < ε / 3 by positivity)
  have hG := oscBound_of_dependsOn hS
  set M := oscSum S G with hM
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)) * (Real.exp (6 * Real.exp 1 * T) * M) * T) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (Real.exp (6 * Real.exp 1 * T) * M)).mul_const T
    rwa [zero_mul, zero_mul] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))
  refine ⟨n₀, fun n m hn hnm t ht htT => ?_⟩
  have hlocal : ‖evolution β (cube m) t G - evolution β (cube n) t G‖ ≤ ε / 3 := by
    refine (norm_evolution_sub_le β subset_rfl (cube_subset_cube hnm) hG ht).trans (le_trans ?_ (hn₀ n hn).le)
    have h1 : Real.exp (6 * Real.exp 1 * t) ≤ Real.exp (6 * Real.exp 1 * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT (by positivity))
    have hM0 := hG.nonneg
    gcongr
  have hsplit : evolution β (cube m) t F - evolution β (cube n) t F = evolution β (cube m) t (F - G) +
      (evolution β (cube m) t G - evolution β (cube n) t G) - evolution β (cube n) t (F - G) := by
    rw [map_sub, map_sub]
    abel
  rw [hsplit]
  have h1 := norm_evolution_apply_le β (cube m) ht (F - G)
  have h2 := norm_evolution_apply_le β (cube n) ht (F - G)
  linarith [norm_sub_le (evolution β (cube m) t (F - G) + (evolution β (cube m) t G - evolution β (cube n) t G))
    (evolution β (cube n) t (F - G)), norm_add_le (evolution β (cube m) t (F - G))
    (evolution β (cube m) t G - evolution β (cube n) t G)]

/-- The dynamics on `ℤ³` on the continuous functions: the limit of the evolutions in the cubes `Q_n`. -/
noncomputable def limitEvolution (β t : ℝ) (F : Observable) : Observable :=
  limUnder atTop fun n : ℕ => evolution β (cube n) t F

theorem tendsto_evolution (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) :
    Tendsto (fun n : ℕ => evolution β (cube n) t F) atTop (𝓝 (limitEvolution β t F)) := by
  have hcauchy : CauchySeq fun n : ℕ => evolution β (cube n) t F := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n₀, hn₀⟩ := exists_evolution_near β F t (half_pos hε)
    refine ⟨n₀, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hn₀ n₀ n le_rfl hn t ht le_rfl).trans_lt (half_lt_self hε)
  exact hcauchy.tendsto_limUnder

/-- The convergence is uniform in bounded times. -/
theorem exists_limitEvolution_near (β : ℝ) (F : Observable) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → ‖evolution β (cube n) t F - limitEvolution β t F‖ ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := exists_evolution_near β F T hε
  refine ⟨n₀, fun n hn t ht htT => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub (tendsto_evolution β ht F)).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [norm_sub_rev]
  exact hn₀ n m hn hm t ht htT

/-- **The dynamics on `ℤ³` of a continuous function is the limit in the space of the continuous functions.** -/
theorem latticeDynamics_eq_limitEvolution (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) :
    latticeDynamics β t F = limitEvolution β t F := by
  funext ξ
  unfold latticeDynamics
  have h1 : Tendsto (fun n : ℕ => evolution β (cube n) t F ξ) atTop (𝓝 (limitEvolution β t F ξ)) :=
    ((ContinuousMap.evalCLM ℝ ξ).continuous.tendsto _).comp (tendsto_evolution β ht F)
  simp only [cubeDynamics_eq_evolution]
  exact h1.limUnder_eq

theorem norm_limitEvolution_le (β : ℝ) {t : ℝ} (ht : 0 ≤ t) (F : Observable) : ‖limitEvolution β t F‖ ≤ ‖F‖ :=
  le_of_tendsto (tendsto_evolution β ht F).norm
    (Eventually.of_forall fun n => norm_evolution_apply_le β (cube n) ht F)

/-- The semigroup law. -/
theorem limitEvolution_add (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (F : Observable) :
    limitEvolution β (s + t) F = limitEvolution β s (limitEvolution β t F) := by
  refine tendsto_nhds_unique (tendsto_evolution β (add_nonneg hs ht) F) ?_
  have hzero : Tendsto (fun n : ℕ => evolution β (cube n) s (evolution β (cube n) t F - limitEvolution β t F)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_evolution_apply_le β (cube n) hs _) ?_
    have h1 := ((tendsto_evolution β ht F).sub_const (limitEvolution β t F)).norm
    rwa [sub_self, norm_zero] at h1
  have h2 := hzero.add (tendsto_evolution β hs (limitEvolution β t F))
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [map_sub, sub_add_cancel, evolution_add]

/-! ### The generator -/

theorem continuous_evolution_time (β : ℝ) (Λ : Finset Site) (G : Observable) :
    Continuous fun s : ℝ => evolution β Λ s G :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_evolution β Λ G s).continuousAt

/-- The dynamics is continuous in the time `t ≥ 0`, in the maximum norm. -/
theorem continuous_limitEvolution_time (β : ℝ) (G : Observable) :
    Continuous fun s : ℝ => limitEvolution β (max s 0) G := by
  have hunif : TendstoLocallyUniformly (fun (n : ℕ) (s : ℝ) => evolution β (cube n) (max s 0) G)
      (fun s => limitEvolution β (max s 0) G) atTop := by
    refine Metric.tendstoLocallyUniformly_iff.2 fun ε hε s => ?_
    obtain ⟨n₀, hn₀⟩ := exists_limitEvolution_near β G (max (s + 1) 0) (half_pos hε)
    refine ⟨Set.Iio (s + 1), Iio_mem_nhds (lt_add_one s), ?_⟩
    filter_upwards [eventually_ge_atTop n₀] with n hn r hr
    rw [dist_comm, dist_eq_norm]
    exact (hn₀ n hn (max r 0) (le_max_right _ _) (max_le_max (le_of_lt hr) le_rfl)).trans_lt (half_lt_self hε)
  exact hunif.continuous (Frequently.of_forall fun n =>
    (continuous_evolution_time β (cube n) G).comp (continuous_id.max continuous_const))

/-- On a function of the spins in `S` the generator in a set that contains `S` is the sum over `S`. -/
theorem generator_eq_of_dependsOn (β : ℝ) {S Λ : Finset Site} (hS : S ⊆ Λ) {F : Observable}
    (hF : _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site)) : generator β Λ F = generator β S F := by
  rw [generator_apply, generator_apply]
  refine (Finset.sum_subset hS fun x _ hx => ?_).symm
  rw [siteOp_eq_self β hF fun hxS => hx hxS, sub_self]

/-- **The integrated generator equation** `P_t F = F + ∫_0^t P_s L F ds`, for a function `F` of finitely many spins. -/
theorem limitEvolution_eq_integral (β : ℝ) {S : Finset Site} {F : Observable}
    (hF : _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site)) {t : ℝ} (ht : 0 ≤ t) :
    limitEvolution β t F = F + ∫ s in (0 : ℝ)..t, limitEvolution β (max s 0) (generator β S F) := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube S
  have hcont : ∀ n : ℕ, Continuous fun s : ℝ => evolution β (cube n) (max s 0) (generator β S F) := fun n =>
    (continuous_evolution_time β (cube n) _).comp (continuous_id.max continuous_const)
  have hlim : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..t, evolution β (cube n) (max s 0) (generator β S F)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, limitEvolution β (max s 0) (generator β S F))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖generator β S F‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n => (hcont n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ =>
        norm_evolution_apply_le β (cube n) (le_max_right s 0) _
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ => tendsto_evolution β (le_max_right s 0) _
  refine tendsto_nhds_unique (tendsto_evolution β ht F) ((tendsto_const_nhds.add hlim).congr' ?_)
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r => evolution β (cube n) r F)
      (evolution β (cube n) (max s 0) (generator β S F)) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have h1 := hasDerivAt_evolution β (cube n) F s
    rw [max_eq_left hs.1]
    rwa [generator_eq_of_dependsOn β (hn₀ n hn) hF] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hcont n).intervalIntegrable 0 t), evolution_zero,
    add_sub_cancel]

/-- **The generator.**  For a function of the spins in `S`, `P_t F` has the derivative `P_t L F` with
`L F = ∑ x ∈ S, (E_x F - F)`, in the maximum norm, one-sided at `t = 0`. -/
theorem hasDerivWithinAt_limitEvolution (β : ℝ) {S : Finset Site} {F : Observable}
    (hF : _root_.DependsOn (F : (Site → Bool) → ℝ) (S : Set Site)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => limitEvolution β s F) (limitEvolution β t (generator β S F)) (Set.Ici 0) t := by
  have h1 := (((continuous_limitEvolution_time β (generator β S F)).integral_hasStrictDerivAt 0
    t).hasDerivAt.const_add F).hasDerivWithinAt (s := Set.Ici 0)
  rw [max_eq_left ht] at h1
  exact h1.congr (fun s hs => limitEvolution_eq_integral β hF hs) (limitEvolution_eq_integral β hF ht)

end CriticalGlauber
