-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Definitions
public import CriticalGlauber.Infinite.Limit

/-!
# The heat-bath dynamics on the infinite lattice (Section 6)

For every coupling `β ≥ 0` the dynamics in the cubes `Q_n`, with the spins outside frozen, converge for every continuous
function, uniformly in the start and in bounded times.  The limits form a semigroup with the generator `∑_x (E_x - 1)`.
-/

@[expose] public section

namespace CriticalGlauber

open Filter Topology

theorem latticeDynamics_converges {β : ℝ} (hβ : 0 ≤ β) {F : (Site → Bool) → ℝ} (hF : Continuous F) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ ξ : Site → Bool,
      |cubeDynamics β n t F ξ - latticeDynamics β t F ξ| ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := exists_limitEvolution_near β ⟨F, hF⟩ T hε
  refine ⟨n₀, fun n hn t ht htT ξ => ?_⟩
  have h1 := latticeDynamics_eq_limitEvolution β ht ⟨F, hF⟩
  have h2 := cubeDynamics_eq_evolution β n t ⟨F, hF⟩ ξ
  rw [ContinuousMap.coe_mk] at h1 h2
  rw [h1, h2]
  exact (ContinuousMap.norm_coe_le_norm _ ξ).trans (hn₀ n hn t ht htT)

theorem latticeDynamics_continuous {β : ℝ} (hβ : 0 ≤ β) {F : (Site → Bool) → ℝ} (hF : Continuous F) {t : ℝ}
    (ht : 0 ≤ t) : Continuous (latticeDynamics β t F) := by
  have h1 := latticeDynamics_eq_limitEvolution β ht ⟨F, hF⟩
  rw [ContinuousMap.coe_mk] at h1
  rw [h1]
  exact (limitEvolution β t ⟨F, hF⟩).continuous

theorem latticeDynamics_zero (β : ℝ) (F : (Site → Bool) → ℝ) : latticeDynamics β 0 F = F := by
  funext ξ
  have hcube : ∀ n : ℕ, cubeDynamics β n 0 F ξ = F ξ := by
    intro n
    unfold cubeDynamics heatBathSemigroup
    rw [tsum_eq_single 0 fun k hk => by rw [mul_zero, zero_pow hk, mul_zero, zero_div, zero_mul]]
    simp [extend_restrict_self]
  unfold latticeDynamics
  simp only [hcube]
  exact tendsto_const_nhds.limUnder_eq

theorem latticeDynamics_add {β : ℝ} (hβ : 0 ≤ β) {F : (Site → Bool) → ℝ} (hF : Continuous F) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : latticeDynamics β (s + t) F = latticeDynamics β s (latticeDynamics β t F) := by
  have h1 := latticeDynamics_eq_limitEvolution β (add_nonneg hs ht) ⟨F, hF⟩
  have h2 := latticeDynamics_eq_limitEvolution β ht ⟨F, hF⟩
  rw [ContinuousMap.coe_mk] at h1 h2
  rw [h1, h2, latticeDynamics_eq_limitEvolution β hs, limitEvolution_add β hs ht]

theorem latticeDynamics_hasDerivWithinAt {β : ℝ} (hβ : 0 ≤ β) {S : Finset Site} {F : (Site → Bool) → ℝ}
    (hF : _root_.DependsOn F (S : Set Site)) (ξ : Site → Bool) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => latticeDynamics β s F ξ)
      (latticeDynamics β t (fun σ => ∑ x ∈ S, (kernelMean β {x} F σ - F σ)) ξ) (Set.Ici 0) t := by
  set G : Observable := ⟨F, continuous_of_dependsOn hF⟩ with hG
  have hgen : (fun σ => ∑ x ∈ S, (kernelMean β {x} F σ - F σ)) = generator β S G := by
    funext σ
    rw [generator_apply, ContinuousMap.sum_apply]
    rfl
  have h1 := (ContinuousMap.evalCLM ℝ ξ).hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_limitEvolution β (F := G) hF ht)
  rw [hgen, latticeDynamics_eq_limitEvolution β ht]
  exact h1.congr (fun s hs => congrFun (latticeDynamics_eq_limitEvolution β hs G) ξ)
    (congrFun (latticeDynamics_eq_limitEvolution β ht G) ξ)

end CriticalGlauber
