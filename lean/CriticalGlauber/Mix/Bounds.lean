-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Torus.Patch
public import CriticalGlauber.Proofs.Mixing
public import CriticalGlauber.Proofs.Volume

/-!
# From the factorization to all bounds of Theorem 1.1

`bounds_of_decoupling`: a decoupling estimate on `ℤ³` for couplings up to `β`, at all scales up to `M`, gives `MixingBounds` with the constant
`C (2 + L)^C exp (C (L / M)²)` for regions in a box of side `L` and for the periodic box.  The number `C` depends only on an upper bound of `β` and
on the constant of the estimate.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

variable {Λ : Finset Site} {μ : Config Λ → ℝ} {L M : ℕ} {K₁ K₂ : ℝ}

theorem SiteDec.reveal (hμ1 : ∑ σ, μ σ = 1) (h : SiteDec μ K₁) : RevealBound μ K₁ := fun x hx S hS hxS σ => by
  have h1 := h ∅ S x hx (notMem_empty x) hxS σ
  rw [empty_union, empty_union, mass_empty hμ1, mul_one, ← insert_eq] at h1
  simpa only [mass_eq_cylinder] using h1

theorem SiteDec.mono (hμ : ∀ σ, 0 < μ σ) (h : SiteDec μ K₁) {K : ℝ} (hK : K₁ ≤ K) : SiteDec μ K :=
  fun O W x hx hxO hxW => (h O W x hx hxO hxW).mono hμ hK

theorem LatticeLaw.mono (h : LatticeLaw μ L M K₁ K₂) {K : ℝ} (hK : K₁ ≤ K) : LatticeLaw μ L M K K₂ :=
  { h with cost₁ := h.cost₁.trans hK, site := h.site.mono h.pos hK }

/-- All bounds from a factorization constant `A`, for a law on at most `N` sites. -/
theorem LatticeLaw.mixingBounds (h : LatticeLaw μ L M K₁ K₂) (hne : Λ.Nonempty) {A N B : ℝ} (hA : 1 ≤ A)
    (hent : ∀ f : Config Λ → ℝ, (∀ σ, 0 ≤ f σ) → entropy μ f ≤ A * singleEnt μ f)
    (hvar : ∀ f : Config Λ → ℝ, variance μ f ≤ A * dirichletForm μ f) (hN : 1 ≤ N) (hcard : (Λ.card : ℝ) ≤ N)
    (hB : (4 * K₁ + 1316) * A * N ^ 2 ≤ B) : MixingBounds μ B := by
  have hK := h.cost₁
  have hμ := h.pos
  have hA0 : 0 < A := by linarith
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hAB : A ≤ B := by
    refine le_trans ?_ hB
    have h1 : A * 1 ≤ A * N ^ 2 := mul_le_mul_of_nonneg_left hN2 hA0.le
    have h2 : 1 * (A * N ^ 2) ≤ (4 * K₁ + 1316) * (A * N ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB0 : 0 < B := hA0.trans_le hAB
  refine ⟨?_, fun f hf => ?_, fun f hf => ?_, fun t ht f hf σ => ?_⟩
  · have := test_function_exists hne hμ
    refine le_ciInf fun f => ?_
    have hv : 0 < variance μ f.val := lt_of_le_of_ne
      (sum_nonneg fun σ _ => mul_nonneg (hμ σ).le (sq_nonneg _)) (Ne.symm f.property)
    rw [le_div_iff₀ hv, inv_mul_le_iff₀ hB0]
    exact (hvar f.val).trans (mul_le_mul_of_nonneg_right hAB (dirichlet_nonneg hμ _))
  · exact (hent f hf).trans (mul_le_mul_of_nonneg_right hAB (singleEnt_nonneg hμ hf))
  · have hs := singleEnt_nonneg hμ fun σ => (hf σ).le
    exact (hent f fun σ => (hf σ).le).trans ((mul_le_mul_of_nonneg_right hAB hs).trans
      (mul_le_mul_of_nonneg_left (singleEnt_le_pair hμ hf) hB0.le))
  · have hn1 : (1 : ℝ) ≤ Λ.card := by exact_mod_cast hne.card_pos
    have hz : 0 ≤ (Λ.card : ℝ) * t := mul_nonneg (by linarith) (hB0.le.trans ht)
    have hpoly := h8_poly_bound K₁ Λ.card N A hK hn1 hcard hN A le_rfl hA
    refine h7_poisson_bound _ _ (expect μ f) hz (hpoly.trans (mul_le_mul_of_nonneg_left (hB.trans ht) (by linarith)))
      (fun k => (heatBathStep μ)^[k] f σ) (fun k => unit_error hμ h.sum hne hf k σ)
      (fun k hk => discrete_mixing hμ h.sum hne (h.site.reveal h.sum) hK hA0 hvar hf k hk σ)

theorem MixingBounds.mono (hμ : ∀ σ, 0 < μ σ) {A B : ℝ} (h : MixingBounds μ A) (hA : 0 < A) (hAB : A ≤ B) : MixingBounds μ B where
  gap := (inv_anti₀ hA hAB).trans h.gap
  factorization f hf := (h.factorization f hf).trans (mul_le_mul_of_nonneg_right hAB (singleEnt_nonneg hμ hf))
  logSobolev f hf := (h.logSobolev f hf).trans (mul_le_mul_of_nonneg_right hAB
    ((singleEnt_nonneg hμ fun σ => (hf σ).le).trans (singleEnt_le_pair hμ hf)))
  mixing t ht := h.mixing t (hAB.trans ht)

/-- The constant of the recursion in a cube of side `L`. -/
theorem scaleConst_cube {C₀ : ℝ} (hC : 0 ≤ C₀) (P : ℕ) (hL : 1 ≤ L) :
    1 ≤ scaleConst C₀ P M (fun _ => L) ∧
      scaleConst C₀ P M (fun _ => L) = (L : ℝ) ^ (3 * P) * Real.exp (24 * C₀ * ((L : ℝ) / M) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have he : scaleConst C₀ P M (fun _ => L) = (L : ℝ) ^ (3 * P) * Real.exp (24 * C₀ * ((L : ℝ) / M) ^ 2) := by
    unfold scaleConst
    rw [prod_const, sum_const, card_univ, Fintype.card_fin, ← pow_mul]
    congr 2
    rw [nsmul_eq_mul]
    push_cast
    ring
  refine ⟨?_, he⟩
  rw [he]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (Real.one_le_exp (by positivity))

/-- **All bounds from the decoupling estimate**, for regions and for the periodic box. -/
theorem bounds_of_decoupling (b K : ℝ) (hb : 0 ≤ b) (hK : 0 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (β R : ℝ) (M : ℕ), β ≤ b → 50 ≤ M → (M : ℝ) ≤ R →
    DecouplingUpTo β 1 1 R K → ∀ L : ℕ, 2 ≤ L →
      (∀ (a : Site) (Λ : Finset Site), InBox Λ a L → Λ.Nonempty →
        ∀ (J : Couplings) (h : Site → ℝ) (η : Site → Bool), CouplingsBetween J β →
          MixingBounds (isingMeasure Λ J h η) (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2))) ∧
      ∀ (J : Couplings) (h : Site → ℝ), CouplingsBetween J β →
        MixingBounds (torusMeasure L J h) (C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2)) := by
  set K₁ := 24 * b with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set C₀ := cutCost K₁ (2 * K) with hC₀
  have hC₀0 : 0 ≤ C₀ := cutCost_nonneg hK₁0 (by positivity)
  obtain ⟨P, hP⟩ := exists_recursion_power C₀
  set C := (4 * K₁ + 1316) + (3 * P + 6) + 24 * C₀ with hC
  have hC1 : 1 ≤ C := by have : (0 : ℝ) ≤ P := Nat.cast_nonneg P; linarith
  refine ⟨C, hC1, fun β R M hβ hM hR hdec L hL => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  obtain ⟨hs1, hs2⟩ := scaleConst_cube (M := M) hC₀0 P (by omega : 1 ≤ L)
  have hfinal : (4 * K₁ + 1316) * scaleConst C₀ P M (fun _ => L) * ((L : ℝ) ^ 3) ^ 2 ≤
      C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2) := by
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
    have hpow : (L : ℝ) ^ (3 * P) * ((L : ℝ) ^ 3) ^ 2 ≤ (2 + L : ℝ) ^ C := by
      rw [← pow_mul, ← pow_add, ← Real.rpow_natCast]
      refine (Real.rpow_le_rpow (by linarith) (by linarith : (L : ℝ) ≤ 2 + L) (Nat.cast_nonneg _)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_)
      push_cast
      linarith
    have hexp : Real.exp (24 * C₀ * ((L : ℝ) / M) ^ 2) ≤ Real.exp (C * ((L : ℝ) / M) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    rw [hs2]
    calc (4 * K₁ + 1316) * ((L : ℝ) ^ (3 * P) * Real.exp (24 * C₀ * ((L : ℝ) / M) ^ 2)) * ((L : ℝ) ^ 3) ^ 2
        = (4 * K₁ + 1316) * ((L : ℝ) ^ (3 * P) * ((L : ℝ) ^ 3) ^ 2) * Real.exp (24 * C₀ * ((L : ℝ) / M) ^ 2) := by ring
      _ ≤ C * (2 + L : ℝ) ^ C * Real.exp (C * ((L : ℝ) / M) ^ 2) := by
          refine mul_le_mul (mul_le_mul (by linarith) hpow (by positivity) (by linarith)) hexp (Real.exp_pos _).le (by positivity)
  have hN : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
  constructor
  · intro a Λ hΛ hne J h η hJ
    have hlaw := ((region_latticeLaw (by omega : 1 ≤ L) hM hΛ hJ h η hK hR hdec).mono (K := K₁) (by linarith))
    have hlaw' : LatticeLaw (isingMeasure Λ J h η) (2 * L) M K₁ (2 * K) :=
      { hlaw with
        cost₂ := by positivity
        patch := fun a ha haL haM O P W hP hW hOP h1 h2 => (hlaw.patch a ha haL haM O P W hP hW hOP h1 h2).mono hlaw.pos (by linarith) }
    have hc : Container (2 * L) Λ a fun _ => L :=
      { mem := fun x hx i => by
          have h1 := hΛ x hx i
          rw [res, Int.emod_eq_of_lt (by omega) (by push_cast; omega)]
          omega
        pos := fun _ => by omega
        size := fun _ => .inr (by omega) }
    obtain ⟨hent, hvar⟩ := hlaw'.factorization hc hP
    exact hlaw'.mixingBounds hne hs1 hent hvar hN (h8_card_bounds hΛ hne).2 hfinal
  · intro J h hJ
    have hlaw := (torus_latticeLaw (by omega : 1 ≤ L) hM hJ h hK hR hdec).mono (K := K₁) (by linarith)
    have hc : Container L (torusBox L) 0 fun _ => L :=
      { mem := fun x hx i => res_lt (by omega) 0 x i
        pos := fun _ => by omega
        size := fun _ => .inl rfl }
    obtain ⟨hent, hvar⟩ := hlaw.factorization hc hP
    have hne : (torusBox L).Nonempty := ⟨0, mem_torusBox.mpr fun i => ⟨le_rfl, by simp; omega⟩⟩
    have hbox : InBox (torusBox L) 0 L := fun x hx i => by simpa using mem_torusBox.mp hx i
    exact hlaw.mixingBounds hne hs1 hent hvar hN (h8_card_bounds hbox hne).2 hfinal

end

end CriticalGlauber
