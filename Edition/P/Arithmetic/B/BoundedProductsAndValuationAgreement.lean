/- Reading edition
Uses bounded products of generators to represent auxiliary quantities simultaneously at
two valuations and transfer comparisons when the valuations agree on the prescribed tests.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace equivalent_valuations_agree

theorem choose_eq_of_pointwise_iff {α : Type} {p q : α → Prop} (h : ∀ x, p x ↔ q x) (hp : ∃ x, p x)
    (hq : ∃ x, q x) : hp.choose = hq.choose := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

section monomialCount
variable {F : Type} [Field F]

theorem bounded_products_mono {N M : ℕ} {L : List F} (h : N ≤ M) : boundedLaurentProducts N L ⊆ boundedLaurentProducts M L := by
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem mem_bounded_products_one {L : List F} {x : F} (hx : x ∈ L) : x ∈ boundedLaurentProducts 1 L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hx
  refine ⟨Pi.single n 1, fun i => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single n (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem one_mem_bounded_products {L : List F} (N : ℕ) : (1 : F) ∈ boundedLaurentProducts N L :=
  ⟨0, fun _ => by simp, by simp⟩

theorem inv_mem_bounded_products2 {N : ℕ} {L : List F} {g : F} (hg : g ∈ boundedLaurentProducts N L) :
    g⁻¹ ∈ boundedLaurentProducts N L := by
  obtain ⟨e, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using he i, ?_⟩
  rw [← Finset.prod_inv_distrib]
  simp [zpow_neg]

theorem mul_mem_bounded_products_of_ne_zero {N M : ℕ} {L : List F} {g h : F} (hg : g ∈ boundedLaurentProducts N L)
    (hh : h ∈ boundedLaurentProducts M L) (h0 : g * h ≠ 0) : g * h ∈ boundedLaurentProducts (N + M) L := by
  obtain ⟨e, he, rfl⟩ := hg
  obtain ⟨e', heBound2, rfl⟩ := hh
  have hg0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0)
  have hhNonneg2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0)
  refine ⟨e + e', fun i => ?_, ?_⟩
  · have h1 := abs_add_le (e i) (e' i)
    have h2 := he i
    have h3 := heBound2 i
    show |e i + e' i| ≤ ((N + M : ℕ) : ℤ)
    push_cast
    linarith
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hL : L.get i = 0
    · have h1 : e i = 0 := by
        by_contra hNonzero
        exact hg0 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNonzero])
      have h2 : e' i = 0 := by
        by_contra hNonzero
        exact hhNonneg2 i (Finset.mem_univ _) (by rw [hL, zero_zpow _ hNonzero])
      simp [h1, h2]
    · exact (zpow_add₀ hL _ _).symm

end monomialCount

section Rep
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)

def Represents2 (N : ℕ) (f : Valuation F Γ → Γ) : Prop :=
  ∃ g ∈ boundedLaurentProducts N (comparisonList D δ a ζ), f w = w g ∧ f w' = w' g

def IsCoordinateTransform (b : Fin 4 → F) : Prop := ∃ k i, b = kleinFourPermute k (reorderCoordinates ζ i a)

variable {D w w' δ a ζ}

theorem minor_self (b : Fin 4 → F) (i : Fin 4) : derivativeBracket D b i i = 0 := by simp [derivativeBracket]

theorem minor_mem_generators (i j : Fin 4) : derivativeBracket D a i j ∈ comparisonList D δ a ζ := by
  simp only [comparisonList, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inr ⟨i, j, rfl⟩)

theorem coord_mem_generators2 (j : Fin 4) : a j ∈ comparisonList D δ a ζ := by
  simp only [comparisonList, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_finRange,
    List.mem_ofFn, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))

theorem two_mem_generators : (2 : F) ∈ comparisonList D δ a ζ := by
  simp [comparisonList]

theorem transformed_aux_mem_generators {b : Fin 4 → F} (hb : IsCoordinateTransform a ζ b) : ∀ x ∈
    ([octicDifference b, weightedSymbol D δ b, firstChartExpression D δ b, secondChartExpression D δ b,
        secondChartExpression D δ ![b 0, b 2, b 1, b 3]] ++
      List.ofFn (m768693 D δ b)), x ∈ comparisonList D δ a ζ := by
  obtain ⟨k, i, rfl⟩ := hb
  intro x hx
  unfold comparisonList
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
    List.mem_flatMap.2 ⟨k, List.mem_finRange _, hx⟩⟩))

theorem represents_zero2 {N : ℕ} (hN : 1 ≤ N) : Represents2 D w w' δ a ζ N fun _ => 0 :=
  ⟨derivativeBracket D a 0 0, bounded_products_mono hN (mem_bounded_products_one (minor_mem_generators 0 0)), by simp [minor_self],
    by simp [minor_self]⟩

theorem represents_one (N : ℕ) : Represents2 D w w' δ a ζ N fun _ => 1 :=
  ⟨1, one_mem_bounded_products N, by simp, by simp⟩

theorem represents_mono2 {N M : ℕ} {f : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f) (h : N ≤ M) :
    Represents2 D w w' δ a ζ M f :=
  let ⟨g, hg, h1, h2⟩ := hf; ⟨g, bounded_products_mono h hg, h1, h2⟩

theorem represents_generator {x : F} (hx : x ∈ comparisonList D δ a ζ) : Represents2 D w w' δ a ζ 1 fun v => v x :=
  ⟨x, mem_bounded_products_one hx, rfl, rfl⟩

theorem represents_mul2 {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hN : 1 ≤ N) : Represents2 D w w' δ a ζ (N + M) fun v => f v * h v := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1_2, hGramEq2⟩ := hh
  by_cases h0 : g * g' = 0
  · obtain ⟨z, hz, hOneLeZ2, topGram⟩ := represents_zero2 (D := D) (w := w) (w' := w') (δ := δ) (a := a) (ζ := ζ)
      (N := N + M) (by omega)
    refine ⟨z, hz, ?_, ?_⟩
    · show f w * h w = w z
      rw [e1, e1_2, ← Valuation.map_mul, h0, Valuation.map_zero]; exact hOneLeZ2
    · show f w' * h w' = w' z
      rw [e2, hGramEq2, ← Valuation.map_mul, h0, Valuation.map_zero]; exact topGram
  · exact ⟨g * g', mul_mem_bounded_products_of_ne_zero hg hg' h0, by simp only [e1, e1_2, Valuation.map_mul],
      by simp only [e2, hGramEq2, Valuation.map_mul]⟩

theorem represents_inv2 {N : ℕ} {f : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f) :
    Represents2 D w w' δ a ζ N fun v => (f v)⁻¹ := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  exact ⟨g⁻¹, inv_mem_bounded_products2 hg, by simp only [e1, map_inv₀], by simp only [e2, map_inv₀]⟩

theorem represents_div {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hN : 1 ≤ N) : Represents2 D w w' δ a ζ (N + M) fun v => f v / h v := by
  simpa only [div_eq_mul_inv] using represents_mul2 hf (represents_inv2 hh) hN

theorem represents_pow_succ {N : ℕ} {f : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f) (hN : 1 ≤ N)
    (k : ℕ) : Represents2 D w w' δ a ζ (N * (k + 1)) fun v => f v ^ (k + 1) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h := represents_mul2 ih hf (le_trans hN (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)))
    have e : N * (k + 1 + 1) = N * (k + 1) + N := by ring
    rw [e]
    simpa only [pow_succ] using h

theorem represents_ite_of_iff {N M : ℕ} {f h : Valuation F Γ → Γ} (c : Valuation F Γ → Prop)
    [∀ v, Decidable (c v)] (hc : c w ↔ c w') (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) : Represents2 D w w' δ a ζ (max N M) fun v => if c v then f v else h v := by
  by_cases h1 : c w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    exact ⟨g, bounded_products_mono (le_max_left _ _) hg, by simp only [if_pos h1, e1],
      by simp only [if_pos (hc.1 h1), e2]⟩
  · obtain ⟨g, hg, e1, e2⟩ := hh
    exact ⟨g, bounded_products_mono (le_max_right _ _) hg, by simp only [if_neg h1, e1],
      by simp only [if_neg (fun h2 => h1 (hc.2 h2)), e2]⟩

section Zeta

theorem valuation_eq_one_of_pow_eight_eq_neg_one (hζ : ζ ^ 8 = -1) (v : Valuation F Γ) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le' (by norm_num)).1 h

theorem deriv_eq_zero_of_pow_eight_neg_one [CharZero F] (hζ : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hζ
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  have hz : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  simpa [smul_eq_mul, nsmul_eq_mul, hz] using h

def kleinFourIndex : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem reindex_apply2 (k j : Fin 4) (x : Fin 4 → F) : kleinFourPermute k x j = x (kleinFourIndex k j) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem reindex_indices_comp (k k' j : Fin 4) : kleinFourIndex k' (kleinFourIndex k j) = kleinFourIndex (kleinFourIndex k' k) j := by
  revert k k' j; decide

def sf : Fin 3 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]]

theorem weighted_block_coord_eq_scaled (i : Fin 3) (j : Fin 4) :
    ∃ c : F, (c = 1 ∨ c = ζ) ∧ reorderCoordinates ζ i a j = c * a (sf i j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
    | exact ⟨ζ, Or.inr rfl, rfl⟩

theorem minor_valuation_eq_of_root_scaling [CharZero F] (hζ : ζ ^ 8 = -1) {c1 c2 : F} (h1 : c1 = 1 ∨ c1 = ζ)
    (h2 : c2 = 1 ∨ c2 = ζ) (x y : F) (v : Valuation F Γ) :
    v (c1 * x * D (c2 * y) - c2 * y * D (c1 * x)) = v (x * D y - y * D x) := by
  have hc : ∀ c : F, (c = 1 ∨ c = ζ) → D c = 0 ∧ v c = 1 := by
    rintro c (rfl | rfl)
    · exact ⟨Derivation.map_one_eq_zero D, Valuation.map_one v⟩
    · exact ⟨deriv_eq_zero_of_pow_eight_neg_one hζ, valuation_eq_one_of_pow_eight_eq_neg_one hζ v⟩
  obtain ⟨d1, v1⟩ := hc c1 h1
  obtain ⟨d2, v2⟩ := hc c2 h2
  have e : c1 * x * D (c2 * y) - c2 * y * D (c1 * x) = c1 * c2 * (x * D y - y * D x) := by
    simp only [Derivation.leibniz, d1, d2, smul_eq_mul, mul_zero, add_zero, smul_zero]
    ring
  rw [e, Valuation.map_mul, Valuation.map_mul, v1, v2, one_mul, one_mul]

theorem transformed_tuple_reindex {b : Fin 4 → F} (hb : IsCoordinateTransform a ζ b) (k : Fin 4) :
    IsCoordinateTransform a ζ (kleinFourPermute k b) := by
  obtain ⟨k', i, rfl⟩ := hb
  exact ⟨kleinFourIndex k' k, i, funext fun j => by simp only [reindex_apply2, reindex_indices_comp]⟩

theorem transformed_tuple_self : IsCoordinateTransform a ζ a := ⟨0, 0, rfl⟩

theorem transformed_tuple_select (q : Fin 3 × Bool) : IsCoordinateTransform a ζ (selectedColumn a ζ q) := by
  obtain ⟨i, s⟩ := q
  cases s
  · exact ⟨0, i, rfl⟩
  · exact ⟨2, i, rfl⟩

theorem exists_coord_with_same_valuations (hζ : ζ ^ 8 = -1) {b : Fin 4 → F} (hb : IsCoordinateTransform a ζ b) (j : Fin 4) :
    ∃ j', ∀ v : Valuation F Γ, v (b j) = v (a j') := by
  obtain ⟨k, i, rfl⟩ := hb
  obtain ⟨c, hc, e⟩ := weighted_block_coord_eq_scaled (a := a) (ζ := ζ) i (kleinFourIndex k j)
  refine ⟨sf i (kleinFourIndex k j), fun v => ?_⟩
  rw [reindex_apply2, e, Valuation.map_mul]
  rcases hc with rfl | rfl
  · rw [Valuation.map_one, one_mul]
  · rw [valuation_eq_one_of_pow_eight_eq_neg_one hζ v, one_mul]

theorem exists_minor_with_same_valuations [CharZero F] (hζ : ζ ^ 8 = -1) {b : Fin 4 →
    F} (hb : IsCoordinateTransform a ζ b) (i j : Fin 4) :
    ∃ i' j', ∀ v : Valuation F Γ, v (derivativeBracket D b i j) = v (derivativeBracket D a i' j') := by
  obtain ⟨k, l, rfl⟩ := hb
  obtain ⟨c1, hc1, e1⟩ := weighted_block_coord_eq_scaled (a := a) (ζ := ζ) l (kleinFourIndex k i)
  obtain ⟨c2, hcBound3, e2⟩ := weighted_block_coord_eq_scaled (a := a) (ζ := ζ) l (kleinFourIndex k j)
  refine ⟨sf l (kleinFourIndex k i), sf l (kleinFourIndex k j), fun v => ?_⟩
  simp only [derivativeBracket, reindex_apply2, e1, e2]
  exact minor_valuation_eq_of_root_scaling hζ hc1 hcBound3 _ _ v

end Zeta

section HomogeneousComponentVanishing
variable (H : ∀ g ∈ pairing_radical_bound D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1))
include H

theorem represented_le_iff {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w ≤ h w ↔ f w' ≤ h w' := by
  obtain ⟨g, hg, e1, e2⟩ := hf
  obtain ⟨g', hg', e1_2, hGramEq2⟩ := hh
  rw [e1, e2, e1_2, hGramEq2]
  by_cases h0 : g = 0
  · simp [h0]
  have hn : ∀ v : Valuation F Γ, ¬ v g ≤ 0 := fun v hWitness =>
    h0 ((Valuation.zero_iff v).1 (le_antisymm hWitness zero_le'))
  by_cases hAtZero : g' = 0
  · simp only [hAtZero, Valuation.map_zero]
    exact iff_of_false (hn w) (hn w')
  have hm : g * g'⁻¹ ∈ boundedLaurentProducts 200 (comparisonList D δ a ζ) :=
    bounded_products_mono hNM (mul_mem_bounded_products_of_ne_zero hg (inv_mem_bounded_products2 hg')
        (mul_ne_zero h0 (inv_ne_zero hAtZero)))
  have := H _ hm
  have p1 : 0 < w g' := (Valuation.pos_iff w).2 hAtZero
  have p2 : 0 < w' g' := (Valuation.pos_iff w').2 hAtZero
  simp only [Valuation.map_mul, map_inv₀, ← div_eq_mul_inv, Valuation.map_div, div_le_one₀ p1,
    div_le_one₀ p2]
    at this
  exact this

theorem represented_lt_iff {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w < h w ↔ f w' < h w' := by
  rw [← not_le, ← not_le, represented_le_iff H hh hf (by omega)]

theorem represented_eq_iff {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hNM : N + M ≤ 200) : f w = h w ↔ f w' = h w' := by
  rw [le_antisymm_iff, le_antisymm_iff, represented_le_iff H hf hh hNM, represented_le_iff H hh hf (by omega)]

theorem represents_max {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    Represents2 D w w' δ a ζ (max N M) fun v => max (f v) (h v) := by
  have hc := represented_le_iff H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, bounded_products_mono (le_max_right _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_right h1, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_right (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, bounded_products_mono (le_max_left _ _) hg, ?_, ?_⟩
    · show max (f w) (h w) = w g
      rw [max_eq_left (not_le.1 h1).le, e1]
    · show max (f w') (h w') = w' g
      rw [max_eq_left (not_le.1 h2).le, e2]

theorem represents_min {N M : ℕ} {f h : Valuation F Γ → Γ} (hf : Represents2 D w w' δ a ζ N f)
    (hh : Represents2 D w w' δ a ζ M h) (hNM : N + M ≤ 200) :
    Represents2 D w w' δ a ζ (max N M) fun v => min (f v) (h v) := by
  have hc := represented_le_iff H hf hh hNM
  by_cases h1 : f w ≤ h w
  · obtain ⟨g, hg, e1, e2⟩ := hf
    refine ⟨g, bounded_products_mono (le_max_left _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_left h1, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_left (hc.1 h1), e2]
  · have h2 : ¬ f w' ≤ h w' := fun h2 => h1 (hc.2 h2)
    obtain ⟨g, hg, e1, e2⟩ := hh
    refine ⟨g, bounded_products_mono (le_max_right _ _) hg, ?_, ?_⟩
    · show min (f w) (h w) = w g
      rw [min_eq_right (not_le.1 h1).le, e1]
    · show min (f w') (h w') = w' g
      rw [min_eq_right (not_le.1 h2).le, e2]

theorem represents_univ_sup {ι : Type} [Fintype ι] [Nonempty ι] {N : ℕ} (f : ι → Valuation F Γ → Γ)
    (hf : ∀ i, Represents2 D w w' δ a ζ N (f i)) (hN : N + N ≤ 200) :
    Represents2 D w w' δ a ζ N fun v => Finset.univ.sup fun i => f i v := by
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_max_image Finset.univ (fun i => f i w)
    Finset.univ_nonempty
  have hPivotNeZero : ∀ i, f i w' ≤ f i0 w' := fun i =>
    (represented_le_iff H (hf i) (hf i0) hN).1 (hiBound3 i (Finset.mem_univ _))
  obtain ⟨g, hg, e1, e2⟩ := hf i0
  refine ⟨g, hg, ?_, ?_⟩
  · show (Finset.univ.sup fun i => f i w) = w g
    rw [← e1]
    exact le_antisymm (Finset.sup_le fun i _ => hiBound3 i (Finset.mem_univ _))
      (Finset.le_sup (f := fun i => f i w) (Finset.mem_univ i0))
  · show (Finset.univ.sup fun i => f i w') = w' g
    rw [← e2]
    exact le_antisymm (Finset.sup_le fun i _ => hPivotNeZero i)
      (Finset.le_sup (f := fun i => f i w') (Finset.mem_univ i0))

end HomogeneousComponentVanishing

section AdmissibleTransformation
variable [CharZero F] (H : ∀ g ∈ pairing_radical_bound D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) (hζ : ζ ^ 8 = -1)

theorem represents_two : Represents2 D w w' δ a ζ 1 fun v => v 2 := represents_generator two_mem_generators

theorem represents_four : Represents2 D w w' δ a ζ 2 fun v => v 4 := by
  obtain ⟨g, hg, e1, e2⟩ := represents_pow_succ (represents_two (D := D) (w := w) (w' := w') (δ := δ) (a := a)
    (ζ := ζ)) le_rfl 1
  have e : ∀ v : Valuation F Γ, v 4 = v 2 ^ 2 := fun v => by
    rw [← Valuation.map_pow]; norm_num
  exact ⟨g, hg, by show w 4 = w g; rw [e]; exact e1, by show w' 4 = w' g; rw [e]; exact e2⟩

variable {b : Fin 4 → F} (hb : IsCoordinateTransform a ζ b)
include H hζ hb

theorem represents_transformed_coord (j : Fin 4) : Represents2 D w w' δ a ζ 1 fun v => v (b j) := by
  obtain ⟨j', hj⟩ := exists_coord_with_same_valuations hζ hb j
  exact ⟨a j', mem_bounded_products_one (coord_mem_generators2 j'), hj w, hj w'⟩

theorem represents_transformed_minor (i j : Fin 4) : Represents2 D w w' δ a ζ 1 fun v => v (derivativeBracket D b i j) := by
  obtain ⟨i', j', hj⟩ := exists_minor_with_same_valuations (D := D) hζ hb i j
  exact ⟨derivativeBracket D a i' j', mem_bounded_products_one (minor_mem_generators i' j'), hj w, hj w'⟩

theorem represents_coord_sup : Represents2 D w w' δ a ζ 1 fun v => n746359 v b :=
  represents_univ_sup H (fun i v => v (b i)) (fun i => represents_transformed_coord H hζ hb i) (by norm_num)

theorem represents_normalized_first_pair : Represents2 D w w' δ a ζ 2 fun v => e721402 v b :=
  represents_mono2 (represents_div (represents_max H (represents_transformed_coord H hζ hb 0)
      (represents_transformed_coord H hζ hb 1) (by norm_num))
    (represents_coord_sup H hζ hb) (by norm_num)) (by norm_num)

theorem represents_normalized_octic_diff : Represents2 D w w' δ a ζ 9 fun v => o097893 v b :=
  represents_mono2 (represents_div (represents_generator (transformed_aux_mem_generators hb _ (by simp)))
    (represents_pow_succ (represents_coord_sup H hζ hb) le_rfl 7) le_rfl) (by norm_num)

theorem represents_normalized_first_minor : Represents2 D w w' δ a ζ 3 fun v => normalizedFirstMinor D v b :=
  represents_mono2 (represents_div (represents_transformed_minor H hζ hb 0 1) (represents_pow_succ
      (represents_coord_sup H hζ hb) le_rfl 1) le_rfl)
    (by norm_num)

theorem represents_normalized_aux_minor (k : Fin 4) : Represents2 D w w' δ a ζ 4 fun v => normalizedCubicMinor D v δ b k :=
  represents_mono2 (represents_div (represents_generator (transformed_aux_mem_generators hb _
    (List.mem_append.2 (Or.inr ((List.mem_ofFn' _ _).2 ⟨k, rfl⟩)))))
    (represents_pow_succ (represents_coord_sup H hζ hb) le_rfl 2) le_rfl) (by norm_num)

theorem represents_normalized_aux_minor_sup : Represents2 D w w' δ a ζ 4 fun v => normalizedCubicMinorSup D v δ b :=
  represents_univ_sup H (fun k v => normalizedCubicMinor D v δ b k) (fun k => represents_normalized_aux_minor H hζ hb k) (by norm_num)

theorem represents_normalized_minor_sup : Represents2 D w w' δ a ζ 3 fun v => f670928 D v b :=
  represents_mono2 (represents_div (represents_univ_sup H (fun (q : Fin 4 × Fin 4) v => v (derivativeBracket D b q.1 q.2))
    (fun (q : Fin 4 × Fin 4) => represents_transformed_minor H hζ hb q.1 q.2) (by norm_num))
    (represents_pow_succ (represents_coord_sup H hζ hb) le_rfl 1) le_rfl) (by norm_num)

theorem represents_normalized_pair_minors : Represents2 D w w' δ a ζ 3 fun v => o153732 D v b :=
  represents_mono2 (represents_div (represents_max H (represents_transformed_minor H hζ hb 0 1)
      (represents_transformed_minor H hζ hb 2 3) (by norm_num))
    (represents_pow_succ (represents_coord_sup H hζ hb) le_rfl 1) (by norm_num)) (by norm_num)

theorem represents_normalized_pair_min : Represents2 D w w' δ a ζ 2 fun v => pairMaxRatio v b :=
  represents_mono2 (represents_div (represents_min H
    (represents_max H (represents_transformed_coord H hζ hb 0) (represents_transformed_coord H hζ hb 1) (by norm_num))
    (represents_max H (represents_transformed_coord H hζ hb 2) (represents_transformed_coord H hζ hb 3) (by norm_num)) (by norm_num))
    (represents_coord_sup H hζ hb) (by norm_num)) (by norm_num)

theorem represents_octic_max_quotient : Represents2 D w w' δ a ζ 56 fun v => p531163 D v b :=
  represents_mono2 (represents_div
    (represents_mul2 (represents_pow_succ (represents_normalized_minor_sup H hζ hb) (by norm_num) 3)
        (represents_pow_succ (represents_normalized_octic_diff H hζ hb) (by norm_num) 1)
      (by norm_num))
    (represents_mul2 (represents_pow_succ (represents_normalized_first_pair H hζ hb) (by norm_num) 3)
      (represents_max H (represents_normalized_octic_diff H hζ hb) (represents_mul2 represents_four
          (represents_pow_succ (represents_normalized_first_pair H hζ hb) (by norm_num) 7)
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

theorem represents_symbol_branch_max : Represents2 D w w' δ a ζ 56 fun v => primaryBoundSquared D v δ b :=
  represents_mono2 (represents_max H
    (represents_max H (represents_pow_succ (represents_mul2 (represents_normalized_pair_minors H hζ hb)
        (represents_normalized_minor_sup H hζ hb) (by norm_num)) (by norm_num) 1)
      (represents_octic_max_quotient H hζ hb) (by norm_num))
    (represents_ite_of_iff (fun v => o097893 v b < e721402 v b ^ 8)
      (represented_lt_iff H (represents_normalized_octic_diff H hζ hb) (represents_pow_succ
          (represents_normalized_first_pair H hζ hb) (by norm_num) 7) (by norm_num))
      (represents_pow_succ (represents_generator (transformed_aux_mem_generators hb _ (by simp))) le_rfl 1) (represents_zero2 le_rfl))
    (by norm_num)) (by norm_num)

theorem represents_selected_aux_value : Represents2 D w w' δ a ζ 2 fun v => chartBound5 D v δ b :=
  represents_mono2 (represents_mul2 (represents_coord_sup H hζ hb)
    (represents_ite_of_iff (fun v => v (b 0) = n746359 v b)
      (represented_eq_iff H (represents_transformed_coord H hζ hb 0) (represents_coord_sup H hζ hb) (by norm_num))
      (represents_generator (transformed_aux_mem_generators hb _ (by simp)))
      (represents_ite_of_iff (fun v => v (b 2) = n746359 v b)
        (represented_eq_iff H (represents_transformed_coord H hζ hb 2) (represents_coord_sup H hζ hb) (by norm_num))
        (represents_generator (transformed_aux_mem_generators hb _ (by simp))) (represents_generator
            (transformed_aux_mem_generators hb _ (by simp)))))
    le_rfl) (by norm_num)

theorem represents_reindexed_aux_sup : Represents2 D w w' δ a ζ 2 fun v => chartBoundSup D v δ b :=
  represents_univ_sup H (fun k v => chartBound5 D v δ (kleinFourPermute k b)) (fun k =>
      represents_selected_aux_value H hζ (transformed_tuple_reindex hb k))
    (by norm_num)

theorem represents_threshold_branch_value : Represents2 D w w' δ a ζ 6 fun v => secondaryBound D v δ b :=
  represents_mono2 (represents_ite_of_iff (fun v => primaryBoundSquared D v δ b ≤ (v 2 * (e721402 v b * f670928 D v b) ^ 2) ^ 2)
    (represented_le_iff H (represents_symbol_branch_max H hζ hb) (represents_pow_succ (represents_mul2 represents_two
        (represents_pow_succ (represents_mul2 (represents_normalized_first_pair H hζ hb)
      (represents_normalized_minor_sup H hζ hb) (by norm_num)) (by norm_num) 1) le_rfl) (by norm_num) 1) (by norm_num))
    (represents_mul2 (represents_normalized_pair_minors H hζ hb) (represents_normalized_minor_sup H hζ hb)
        (by norm_num)) (represents_reindexed_aux_sup H hζ hb)) (by norm_num)

theorem branch_condition_iff : IsAdmissibleBlock D w δ b ↔ IsAdmissibleBlock D w' δ b := by
  have e1 := represented_lt_iff H (represents_normalized_first_pair H hζ hb) (represents_one 1) (by norm_num)
  have hac : IsCoordinateTransform a ζ (swapPairs3 b) := transformed_tuple_reindex hb 2
  unfold IsAdmissibleBlock
  by_cases h : e721402 w b < 1
  · have h' : e721402 w' b < 1 := e1.1 h
    rw [if_pos h, if_pos h']
    exact and_congr
      (represented_lt_iff H (represents_normalized_first_minor H hζ hb) (represents_mul2
          (represents_normalized_first_pair H hζ hb) (represents_normalized_minor_sup H hζ hb) (by norm_num))
        (by norm_num))
      (represented_lt_iff H (represents_normalized_aux_minor H hζ hb 2) (represents_mul2
          (represents_normalized_first_pair H hζ hb) (represents_normalized_minor_sup H hζ hb) (by norm_num))
        (by norm_num))
  · have h' : ¬ e721402 w' b < 1 := fun h' => h (e1.2 h')
    rw [if_neg h, if_neg h']
    exact and_congr (represented_eq_iff H (represents_normalized_first_pair H hζ hac) (represents_one 1) (by norm_num))
      (and_congr (represented_lt_iff H (represents_normalized_octic_diff H hζ hb) (represents_one 1) (by norm_num))
        (and_congr (represented_lt_iff H (represents_normalized_pair_minors H hζ hb)
            (represents_normalized_minor_sup H hζ hb) (by norm_num))
          (represented_lt_iff H (represents_normalized_aux_minor_sup H hζ hb) (represents_normalized_minor_sup H hζ hb) (by norm_num))))

theorem controlled_approx_iff : LocalConfiguration w b ↔ LocalConfiguration w' b :=
  represented_lt_iff H (represents_normalized_octic_diff H hζ hb) (represents_mul2 represents_four
      (represents_pow_succ (represents_normalized_pair_min H hζ hb) (by norm_num) 7)
    (by norm_num)) (by norm_num)

end AdmissibleTransformation

end Rep

end equivalent_valuations_agree

open equivalent_valuations_agree

theorem equivalent_valuations_agree : EquivalentValuationsAgree := by
  intro K F _ _ _ _ D w w' δ a ζ hζ _ H
  have hch : ∀ q, IsCoordinateTransform a ζ (selectedColumn a ζ q) := transformed_tuple_select
  have hR : ∀ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) ↔ IsAdmissibleBlock D w' δ (selectedColumn a ζ q) :=
      fun q => branch_condition_iff H hζ (hch q)
  have hE : ∀ q, e721402 w (selectedColumn a ζ q) < 1 ↔ e721402 w' (selectedColumn a ζ q) < 1 := fun q =>
    represented_lt_iff H (represents_normalized_first_pair H hζ (hch q)) (represents_one 1) (by norm_num)
  have hxi : Represents2 D w w' δ a ζ 200 fun v => selectedPrimaryBoundSquared D v δ a ζ := by
    by_cases h1 : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q)
    · have hFirst : ∃ q, IsAdmissibleBlock D w' δ (selectedColumn a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = hFirst.choose := choose_eq_of_pointwise_iff hR h1 hFirst
      obtain ⟨g, hg, e1, e2⟩ := represents_symbol_branch_max H hζ (hch h1.choose)
      refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
      · show selectedPrimaryBoundSquared D w δ a ζ = w g
        rw [selectedPrimaryBoundSquared, dif_pos h1]; exact e1
      · show selectedPrimaryBoundSquared D w' δ a ζ = w' g
        rw [selectedPrimaryBoundSquared, dif_pos hFirst, ← hc]; exact e2
    · have hFirst : ¬ ∃ q, IsAdmissibleBlock D w' δ (selectedColumn a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (selectedColumn a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (selectedColumn a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_pointwise_iff hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := represents_pow_succ (represents_max H
          (represents_mul2 (represents_normalized_first_minor H hζ (hch h2.choose))
              (represents_normalized_minor_sup H hζ transformed_tuple_self) (by norm_num))
          (represents_pow_succ (represents_normalized_aux_minor H hζ (hch h2.choose) 2) (by norm_num) 1) (by norm_num))
          (by norm_num) 1
        refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
        · show selectedPrimaryBoundSquared D w δ a ζ = w g
          rw [selectedPrimaryBoundSquared, dif_neg h1, dif_pos h2]; exact e1
        · show selectedPrimaryBoundSquared D w' δ a ζ = w' g
          rw [selectedPrimaryBoundSquared, dif_neg hFirst, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (selectedColumn a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := represents_pow_succ (represents_max H (represents_normalized_minor_sup H hζ transformed_tuple_self)
          (represents_normalized_aux_minor_sup H hζ transformed_tuple_self) (by norm_num)) (by norm_num) 3
        refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
        · show selectedPrimaryBoundSquared D w δ a ζ = w g
          rw [selectedPrimaryBoundSquared, dif_neg h1, dif_neg h2]; exact e1
        · show selectedPrimaryBoundSquared D w' δ a ζ = w' g
          rw [selectedPrimaryBoundSquared, dif_neg hFirst, dif_neg h2']; exact e2
  have hElim2 : Represents2 D w w' δ a ζ 200 fun v => selectedSecondaryBound D v δ a ζ := by
    by_cases h1 : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q)
    · have hFirst : ∃ q, IsAdmissibleBlock D w' δ (selectedColumn a ζ q) := let ⟨q, hq⟩ := h1; ⟨q, (hR q).1 hq⟩
      have hc : h1.choose = hFirst.choose := choose_eq_of_pointwise_iff hR h1 hFirst
      obtain ⟨g, hg, e1, e2⟩ := represents_threshold_branch_value H hζ (hch h1.choose)
      refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
      · show selectedSecondaryBound D w δ a ζ = w g
        rw [selectedSecondaryBound, dif_pos h1]; exact e1
      · show selectedSecondaryBound D w' δ a ζ = w' g
        rw [selectedSecondaryBound, dif_pos hFirst, ← hc]; exact e2
    · have hFirst : ¬ ∃ q, IsAdmissibleBlock D w' δ (selectedColumn a ζ q) := fun ⟨q, hq⟩ => h1 ⟨q, (hR q).2 hq⟩
      by_cases h2 : ∃ q, e721402 w (selectedColumn a ζ q) < 1
      · have h2' : ∃ q, e721402 w' (selectedColumn a ζ q) < 1 := let ⟨q, hq⟩ := h2; ⟨q, (hE q).1 hq⟩
        have hc : h2.choose = h2'.choose := choose_eq_of_pointwise_iff hE h2 h2'
        obtain ⟨g, hg, e1, e2⟩ := represents_reindexed_aux_sup H hζ (hch h2.choose)
        refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
        · show selectedSecondaryBound D w δ a ζ = w g
          rw [selectedSecondaryBound, dif_neg h1, dif_pos h2]; exact e1
        · show selectedSecondaryBound D w' δ a ζ = w' g
          rw [selectedSecondaryBound, dif_neg hFirst, dif_pos h2', ← hc]; exact e2
      · have h2' : ¬ ∃ q, e721402 w' (selectedColumn a ζ q) < 1 := fun ⟨q, hq⟩ => h2 ⟨q, (hE q).2 hq⟩
        obtain ⟨g, hg, e1, e2⟩ := represents_reindexed_aux_sup H hζ transformed_tuple_self
        refine ⟨g, bounded_products_mono (by norm_num) hg, ?_, ?_⟩
        · show selectedSecondaryBound D w δ a ζ = w g
          rw [selectedSecondaryBound, dif_neg h1, dif_neg h2]; exact e1
        · show selectedSecondaryBound D w' δ a ζ = w' g
          rw [selectedSecondaryBound, dif_neg hFirst, dif_neg h2']; exact e2
  have hep : Represents2 D w w' δ a ζ 200 fun v => f670928 D v a :=
      represents_mono2 (represents_normalized_minor_sup H hζ transformed_tuple_self) (by norm_num)
  refine ⟨?_, fun q => ⟨hR q, controlled_approx_iff H hζ (hch q), ?_⟩⟩
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    exacts [hxi, hElim2, hep]
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [represents_mono2 (represents_normalized_first_pair H hζ (hch q)) (by norm_num),
      represents_mono2 (represents_normalized_pair_min H hζ (hch q)) (by norm_num),
      represents_mono2 (represents_normalized_pair_minors H hζ (hch q)) (by norm_num),
          represents_mono2 (represents_normalized_octic_diff H hζ (hch q)) (by norm_num)]

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
