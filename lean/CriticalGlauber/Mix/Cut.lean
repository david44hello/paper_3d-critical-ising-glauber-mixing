-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CriticalGlauber.Mix.Cylinder

/-!
# Cutting a container on the periodic lattice

Sites are compared modulo `L`.  A container is a product of three arcs, each a full circle or at most `6 L / 7` long.  The longest side is
cut: two layers `U` and `W` of a quarter of its length leave the container, and the two rests lie in containers with a side that is at
least by the factor `6 / 7` shorter.  The cost of decoupling `U` and `W` is at most `cutCost K₁ K₂ * (1 + (ℓ / M)²)`: only the two end
layers of `U` count, and they are covered by squares whose side is a fixed part of the smaller of `ℓ` and `M`.
-/

@[expose] public section

namespace CriticalGlauber

open Finset

noncomputable section

/-- The distance of `c` from the multiples of `L`. -/
def cyc (L : ℕ) (c : ℤ) : ℤ := min (c % L) (L - c % L)

/-- The coordinate of `x` in the arcs that begin at `p`. -/
def res (L : ℕ) (p : Site) (x : Site) (i : Fin 3) : ℤ := (x i - p i) % L

theorem res_nonneg {L : ℕ} (hL : 1 ≤ L) (p x : Site) (i : Fin 3) : 0 ≤ res L p x i := Int.emod_nonneg _ (by omega)

theorem res_lt {L : ℕ} (hL : 1 ≤ L) (p x : Site) (i : Fin 3) : res L p x i < L := Int.emod_lt_of_pos _ (by omega)

theorem emod_small {L : ℕ} (hL : 1 ≤ L) {c : ℤ} (h₁ : -(L : ℤ) ≤ c) (h₂ : c < L) :
    c % (L : ℤ) = if 0 ≤ c then c else c + L := by
  split_ifs with h
  · exact Int.emod_eq_of_lt h h₂
  · rw [← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)

theorem sub_emod_res {L : ℕ} (hL : 1 ≤ L) (p x y : Site) (i : Fin 3) :
    (x i - y i) % (L : ℤ) = if 0 ≤ res L p x i - res L p y i then res L p x i - res L p y i
      else res L p x i - res L p y i + L := by
  have h : (x i - y i) % (L : ℤ) = (res L p x i - res L p y i) % L := by
    rw [res, res, ← Int.sub_emod]
    congr 1
    ring
  have hx := res_nonneg hL p x i
  have hx' := res_lt hL p x i
  have hy := res_nonneg hL p y i
  have hy' := res_lt hL p y i
  rw [h, emod_small hL (by omega) (by omega)]

/-- The coordinate when the arc begins `k` later. -/
theorem res_shift {L : ℕ} (hL : 1 ≤ L) (p x : Site) (i : Fin 3) {k : ℤ} (hk : 0 ≤ k) (hk' : k ≤ L) :
    res L (Function.update p i (p i + k)) x i = if k ≤ res L p x i then res L p x i - k else res L p x i - k + L := by
  have h : res L (Function.update p i (p i + k)) x i = (res L p x i - k) % L := by
    rw [res, res, Function.update_self, ← sub_sub, Int.sub_emod, Int.sub_emod ((x i - p i) % (L : ℤ)) k, Int.emod_emod]
  have hx := res_nonneg hL p x i
  have hx' := res_lt hL p x i
  rw [h, emod_small hL (by omega) (by omega)]
  split_ifs <;> omega

theorem res_shift_ne {L : ℕ} (p x : Site) {i j : Fin 3} (h : j ≠ i) (k : ℤ) :
    res L (Function.update p i k) x j = res L p x j := by rw [res, res, Function.update_of_ne h]

/-- Neighbours modulo `L`. -/
def TorusAdj (L : ℕ) (x y : Site) : Prop :=
  ∃ i, (∀ j, j ≠ i → (y j - x j) % (L : ℤ) = 0) ∧ ((y i - x i - 1) % (L : ℤ) = 0 ∨ (y i - x i + 1) % (L : ℤ) = 0)

/-- `V` lies in the product of the arcs of length `s i` that begin at `p i`. -/
structure Container (L : ℕ) (V : Finset Site) (p : Site) (s : Fin 3 → ℕ) : Prop where
  mem : ∀ x ∈ V, ∀ i, res L p x i < s i
  pos : ∀ i, 1 ≤ s i
  size : ∀ i, s i = L ∨ 7 * s i ≤ 6 * L

variable {Λ : Finset Site} {μ : Config Λ → ℝ}

/-- Decoupling of a single site from everything else. -/
def SiteDec (μ : Config Λ → ℝ) (K : ℝ) : Prop :=
  ∀ (O W : Finset Site) (x : Site), x ∈ Λ → x ∉ O → x ∉ W → Dec μ O {x} W K

/-- Decoupling of a patch of diameter `a` from the sites at distance more than `3 a`. -/
def PatchDec (μ : Config Λ → ℝ) (L a : ℕ) (K : ℝ) : Prop :=
  ∀ O P W : Finset Site, P ⊆ Λ → W ⊆ Λ → Disjoint O P → (∀ x ∈ P, ∀ y ∈ P, ∀ i, cyc L (x i - y i) ≤ a) →
    (∀ x ∈ P, ∀ y ∈ W, ∃ i, 3 * (a : ℤ) < cyc L (x i - y i)) → Dec μ O P W K

/-- The Markov property: a set whose neighbours all belong to `O` or to the set itself is independent of the rest, given `O`. -/
def MarkovDec (μ : Config Λ → ℝ) (L : ℕ) : Prop :=
  ∀ O U W : Finset Site, U ⊆ Λ → Disjoint O U → Disjoint U W →
    (∀ x ∈ U, ∀ y ∈ Λ, TorusAdj L x y → y ∈ U ∨ y ∈ O) → Dec μ O U W 0

/-- The constant in the cost of a cut. -/
def cutCost (K₁ K₂ : ℝ) : ℝ := 125000 * K₁ + 200000 * K₂

theorem quarter_facts {ℓ : ℕ} (h : 2 ≤ ℓ) : 1 ≤ max 1 (ℓ / 4) ∧ 2 * max 1 (ℓ / 4) ≤ ℓ ∧ 7 * (ℓ - max 1 (ℓ / 4)) ≤ 6 * ℓ ∧
    4 * max 1 (ℓ / 4) ≤ max 4 ℓ := by
  omega

/-- The number of squares of side `a` that cover a layer. -/
theorem patch_count {ℓ M a : ℕ} (hM : 50 ≤ M) (hℓ : 50 ≤ ℓ) (ha : a = min ℓ M / 50) :
    2 * ((ℓ / a + 1 : ℕ) : ℝ) ^ 2 ≤ 200000 * (1 + ((ℓ : ℝ) / M) ^ 2) := by
  have h100 : min ℓ M ≤ 100 * a := by omega
  have ha1 : 1 ≤ a := by omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have h1 : ((ℓ / a + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) / a + 1 := by
    push_cast
    exact add_le_add_left Nat.cast_div_le 1
  have h2 : (ℓ : ℝ) / a ≤ 100 * (1 + (ℓ : ℝ) / M) := by
    rw [div_le_iff₀ ha0]
    rcases le_total ℓ M with h | h
    · rw [min_eq_left h] at h100
      have h' : (ℓ : ℝ) ≤ 100 * a := by exact_mod_cast h100
      have : 0 ≤ (ℓ : ℝ) / M := by positivity
      nlinarith
    · rw [min_eq_right h] at h100
      have h' : (M : ℝ) ≤ 100 * a := by exact_mod_cast h100
      have h3 : (ℓ : ℝ) = (ℓ : ℝ) / M * M := by field_simp
      have : 0 ≤ (ℓ : ℝ) / M := by positivity
      nlinarith
  have h3 : 0 ≤ (ℓ : ℝ) / M := by positivity
  have h4 : ((ℓ / a + 1 : ℕ) : ℝ) ≤ 101 + 100 * ((ℓ : ℝ) / M) := by linarith
  have h5 : (0 : ℝ) ≤ ((ℓ / a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_self_nonneg ((ℓ : ℝ) / M - 1), pow_le_pow_left₀ h5 h4 2]

section Cost

variable {L : ℕ} {V : Finset Site} {p : Site} {s : Fin 3 → ℕ} {i : Fin 3}

/-- A set in a small container has few sites. -/
theorem card_le_of_container (hL : 1 ≤ L) (hinj : ∀ x ∈ Λ, ∀ y ∈ Λ, (∀ i, (x i - y i) % (L : ℤ) = 0) → x = y) (hV : V ⊆ Λ)
    (hc : Container L V p s) {n : ℕ} (hn : ∀ j, s j ≤ n) : V.card ≤ n ^ 3 := by
  classical
  have hmap : ∀ x ∈ V, (fun j => (res L p x j).toNat) ∈ Fintype.piFinset fun _ : Fin 3 => range n := fun x hx =>
    Fintype.mem_piFinset.mpr fun j => mem_range.mpr (by
      have h1 := hc.mem x hx j
      have h2 := res_nonneg hL p x j
      have h3 := hn j
      omega)
  have hinj' : Set.InjOn (fun x : Site => fun j => (res L p x j).toNat) V := fun x hx y hy h => by
    refine hinj x (hV hx) y (hV hy) fun j => ?_
    have h1 := congrFun h j
    have h2 := res_nonneg hL p x j
    have h3 := res_nonneg hL p y j
    have h4 : res L p x j - res L p y j = 0 := by
      simp only at h1
      omega
    rw [sub_emod_res hL p, h4]
    simp
  calc V.card ≤ (Fintype.piFinset fun _ : Fin 3 => range n).card := card_le_card_of_injOn _ hmap hinj'
    _ = n ^ 3 := by simp

/-- The cost of a small set, site by site. -/
theorem dec_of_sites (hμ : ∀ σ, 0 < μ σ) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (h₁ : SiteDec μ K₁) {O U W : Finset Site} (hU : U ⊆ Λ)
    (hOU : Disjoint O U) (hUW : Disjoint U W) {n : ℕ} (hn : U.card ≤ n) : Dec μ O U W (n * K₁) := by
  classical
  have h := dec_biUnion (μ := μ) hμ (O := O) (W := W) (fun x : Site => {x}) (K := K₁) U fun x hx R hR => by
    refine h₁ (O ∪ R) W x (hU hx) ?_ (disjoint_left.mp hUW hx)
    rw [mem_union, not_or]
    refine ⟨disjoint_right.mp hOU hx, fun hxR => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp (hR hxR)
    exact (ne_of_mem_erase hy) (mem_singleton.mp hxy).symm
  rw [show U.biUnion (fun x : Site => {x}) = U from biUnion_singleton_eq_self] at h
  exact h.mono hμ (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hK₁)

/-- The cost of the first `m` layers in direction `i`, from their two end layers. -/
theorem dec_of_layers (hμ : ∀ σ, 0 < μ σ) (hL : 1 ≤ L) (hV : V ⊆ Λ) (hc : Container L V p s) (hi : ∀ j, s j ≤ s i)
    (hmarkov : MarkovDec μ L) {m a : ℕ} (hm : 1 ≤ m) (hmL : m < L) (ha : 1 ≤ a) {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (h₂ : PatchDec μ L a K₂)
    {W : Finset Site} (hW : W ⊆ V) (hUW : Disjoint (V.filter fun x => res L p x i < m) W)
    (hsep : ∀ x ∈ V, res L p x i < m → ∀ y ∈ W, 3 * (a : ℤ) < cyc L (x i - y i)) :
    Dec μ (Λ \ V) (V.filter fun x => res L p x i < m) W (2 * ((s i / a + 1 : ℕ) : ℝ) ^ 2 * K₂) := by
  classical
  set U := V.filter fun x => res L p x i < m with hU
  set F := U.filter fun x => res L p x i = 0 ∨ res L p x i = m - 1 with hF
  have hFU : F ⊆ U := filter_subset _ _
  have hUV : U ⊆ V := filter_subset _ _
  have hOV : Disjoint (Λ \ V) V := sdiff_disjoint
  -- the index of a square
  set g : Site → Fin 3 → ℕ := fun x j => if j = i then (res L p x j).toNat else (res L p x j).toNat / a with hg
  set I := F.image g with hI
  have hcard : I.card ≤ 2 * (s i / a + 1) ^ 2 := by
    have hsub : I ⊆ Fintype.piFinset fun j => if j = i then ({0, m - 1} : Finset ℕ) else range (s i / a + 1) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      refine Fintype.mem_piFinset.mpr fun j => ?_
      have hx1 := (mem_filter.mp hx).2
      have hxV := hUV (hFU hx)
      simp only [hg]
      split_ifs with hj
      · subst hj
        rw [mem_insert, mem_singleton]
        omega
      · rw [mem_range]
        have h1 := hc.mem x hxV j
        have h2 := hi j
        have h3 : (res L p x j).toNat ≤ s i := by omega
        exact Nat.lt_succ_of_le (Nat.div_le_div_right h3)
    refine (card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl]
    have h1 : ∏ j ∈ univ.erase i, (if j = i then ({0, m - 1} : Finset ℕ) else range (s i / a + 1)).card = (s i / a + 1) ^ 2 := by
      rw [prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), card_range], prod_const,
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    rw [h1]
    exact Nat.mul_le_mul_right _ card_le_two
  -- the end layers, square by square
  have hend : Dec μ (Λ \ V) F W (I.card * K₂) := by
    have hcover : I.biUnion (fun k => F.filter fun x => g x = k) = F := by
      ext x
      simp only [mem_biUnion, mem_filter, hI, mem_image]
      exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨g x, ⟨x, h, rfl⟩, h, rfl⟩⟩
    rw [← hcover]
    refine dec_biUnion hμ _ I fun k hk R hR => ?_
    have hRF : ∀ x ∈ R, x ∈ F ∧ g x ≠ k := fun x hx => by
      obtain ⟨k', hk', hx'⟩ := mem_biUnion.mp (hR hx)
      exact ⟨(mem_filter.mp hx').1, (mem_filter.mp hx').2 ▸ ne_of_mem_erase hk'⟩
    refine h₂ _ _ W ((filter_subset _ _).trans (hFU.trans (hUV.trans hV))) (hW.trans hV) ?_ ?_ ?_
    · rw [disjoint_union_left]
      refine ⟨disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx).2 (hUV (hFU (mem_filter.mp hx').1)), ?_⟩
      exact disjoint_left.mpr fun x hx hx' => (hRF x hx).2 (mem_filter.mp hx').2
    · intro x hx y hy j
      obtain ⟨hxF, hxk⟩ := mem_filter.mp hx
      obtain ⟨hyF, hyk⟩ := mem_filter.mp hy
      have hj : g x j = g y j := by rw [hxk, hyk]
      have hx0 := res_nonneg hL p x j
      have hy0 := res_nonneg hL p y j
      have hx1 := res_lt hL p x j
      have hy1 := res_lt hL p y j
      rw [cyc, sub_emod_res hL p]
      simp only [hg] at hj
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji] at hj
        split_ifs <;> omega
      · rw [ite_eq_right hji, ite_eq_right hji] at hj
        have e1 := Nat.div_add_mod (res L p x j).toNat a
        have e2 := Nat.div_add_mod (res L p y j).toNat a
        have e3 := Nat.mod_lt (res L p x j).toNat ha
        have e4 := Nat.mod_lt (res L p y j).toNat ha
        rw [hj] at e1
        split_ifs <;> omega
    · intro x hx y hy
      have hxU := hFU (mem_filter.mp hx).1
      exact ⟨i, hsep x (hUV hxU) (mem_filter.mp hxU).2 y hy⟩
  -- the inner layers are independent of `W`, given the end layers
  have hinner : Dec μ (Λ \ V ∪ F) (U \ F) W 0 := by
    refine hmarkov _ _ _ (sdiff_subset.trans (hUV.trans hV)) ?_ (hUW.mono_left sdiff_subset) ?_
    · rw [disjoint_union_left]
      exact ⟨hOV.mono_right (sdiff_subset.trans hUV), disjoint_sdiff⟩
    · intro x hx y hy hxy
      obtain ⟨hxU, hxF⟩ := mem_sdiff.mp hx
      have hxm := (mem_filter.mp hxU).2
      by_cases hyV : y ∈ V
      swap
      · exact .inr (mem_union_left _ (mem_sdiff.mpr ⟨hy, hyV⟩))
      have hxne : ¬ (res L p x i = 0 ∨ res L p x i = m - 1) := fun h => hxF (mem_filter.mpr ⟨hxU, h⟩)
      have hx0 := res_nonneg hL p x i
      have hy0 := res_nonneg hL p y i
      have hy1 := res_lt hL p y i
      have hres : res L p y i < m := by
        obtain ⟨j, hj, hj'⟩ := hxy
        by_cases hji : i = j
        · subst hji
          have hq := sub_emod_res hL p y x i
          have hdvd : ∀ c : ℤ, c % (L : ℤ) = 0 → ∃ k, c = L * k := fun c hc => Int.dvd_of_emod_eq_zero hc
          have h1L : (1 : ℤ) % L = 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rcases hj' with h | h
          · have h2 : (y i - x i) % (L : ℤ) = 1 := by
              have h3 : y i - x i = (y i - x i - 1) + 1 := by ring
              rw [h3, Int.add_emod, h, zero_add, Int.emod_emod, h1L]
            rw [h2] at hq
            split_ifs at hq <;> omega
          · have h2 : (x i - y i) % (L : ℤ) = 1 := by
              have h3 : x i - y i = -(y i - x i + 1) + 1 := by ring
              rw [h3, Int.add_emod, Int.emod_eq_zero_of_dvd (dvd_neg.mpr (Int.dvd_of_emod_eq_zero h)), zero_add,
                Int.emod_emod, h1L]
            have hq' := sub_emod_res hL p x y i
            rw [h2] at hq'
            split_ifs at hq' <;> omega
        · have h2 := hj i hji
          rw [sub_emod_res hL p] at h2
          split_ifs at h2 <;> omega
      have hyU : y ∈ U := mem_filter.mpr ⟨hyV, hres⟩
      by_cases hyF : y ∈ F
      · exact .inr (mem_union_right _ hyF)
      · exact .inl (mem_sdiff.mpr ⟨hyU, hyF⟩)
  have h := hend.chain hμ hinner
  rw [union_sdiff_of_subset hFU, add_zero] at h
  refine h.mono hμ (mul_le_mul_of_nonneg_right ?_ hK₂)
  exact_mod_cast hcard

end Cost

end

end CriticalGlauber
