/- Reading edition
Uses bounded products with integer exponents to show that valuations agreeing on unit-ball
membership admit common representatives for total radii and nonzero auxiliary values.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace equivalent_valuations_agree

variable {F : Type} [Field F]

def boundedNonzeroProducts2 (L : List F) (B : ℕ) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ B) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i}

lemma bounded_product_ne_zero {L : List F} {B : ℕ} {g : F} (hg : g ∈ boundedNonzeroProducts2 L B) : g ≠ 0 := by
  obtain ⟨e, -, he, rfl⟩ := hg
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases h : L.get i = 0
  · rw [he i h, zpow_zero]; exact one_ne_zero
  · exact zpow_ne_zero _ h

lemma bounded_products_mono3 {L : List F} {B B' : ℕ} (h : B ≤ B') : boundedNonzeroProducts2 L B ⊆ boundedNonzeroProducts2 L B' := by
  rintro g ⟨e, hb, he, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), he, rfl⟩

lemma bounded_products_subset_comparisons {L : List F} {B : ℕ} (h : B ≤ 400) : boundedNonzeroProducts2 L B ⊆ boundedLaurentProducts 400 L := by
  rintro g ⟨e, hb, -, rfl⟩
  exact ⟨e, fun i => (hb i).trans (by exact_mod_cast h), rfl⟩

lemma one_mem_bounded_products2 (L : List F) : (1 : F) ∈ boundedNonzeroProducts2 L 0 :=
  ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩

lemma mem_bounded_products_of_mem_ne_zero {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) : x ∈ boundedNonzeroProducts2 L 1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> simp,
    fun j hj => ?_, ?_⟩
  · have : j ≠ i := by rintro rfl; exact h0 hj
    simp [this]
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma mul_mem_bounded_products {L : List F} {hBOne hMonoParams : ℕ} {g h : F} (hg : g ∈ boundedNonzeroProducts2 L hBOne) (hh : h ∈ boundedNonzeroProducts2 L hMonoParams) :
    g * h ∈ boundedNonzeroProducts2 L (hBOne + hMonoParams) := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  obtain ⟨f, hb', hf, rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [he i hi, hf i hi], ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hb i) (hb' i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [he i h0, hf i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

lemma inv_mem_bounded_products {L : List F} {B : ℕ} {g : F} (hg : g ∈ boundedNonzeroProducts2 L B) : g⁻¹ ∈ boundedNonzeroProducts2 L B := by
  obtain ⟨e, hb, he, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa using hb i, fun i hi => by simp [he i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

variable (L : List F) (w w' : Valuation F Γ)

def R (B : ℕ) (x x' : Γ) : Prop := (x = 0 ∧ x' = 0) ∨ ∃ g ∈ boundedNonzeroProducts2 L B, x = w g ∧ x' = w' g

def AgreeOnBoundedProducts : Prop := ∀ g ∈ boundedLaurentProducts 400 L, (w g ≤ 1 ↔ w' g ≤ 1)

variable {L w w'}

lemma related_mono {B B' : ℕ} (h : B ≤ B') {x x' : Γ} (hx : R L w w' B x x') : R L w w' B' x x' := by
  rcases hx with h0 | ⟨g, hg, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, bounded_products_mono3 h hg, rfl, rfl⟩

lemma related_one : R L w w' 0 1 1 := Or.inr ⟨1, one_mem_bounded_products2 L, by simp, by simp⟩

lemma related_of_mem_list {x : F} (hx : x ∈ L) : R L w w' 1 (w x) (w' x) := by
  by_cases h0 : x = 0
  · left; simp [h0]
  · exact Or.inr ⟨x, mem_bounded_products_of_mem_ne_zero hx h0, rfl, rfl⟩

lemma related_mul2 {hBOne hMonoParams : ℕ} {x x' y y' : Γ} (hx : R L w w' hBOne x x') (hy : R L w w' hMonoParams y y') :
    R L w w' (hBOne + hMonoParams) (x * y) (x' * y') := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g * h, mul_mem_bounded_products hg hh, by simp, by simp⟩

lemma related_inv2 {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : R L w w' B x⁻¹ x'⁻¹ := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · left; simp
  exact Or.inr ⟨g⁻¹, inv_mem_bounded_products hg, by simp, by simp⟩

lemma related_div {hBOne hMonoParams : ℕ} {x x' y y' : Γ} (hx : R L w w' hBOne x x') (hy : R L w w' hMonoParams y y') :
    R L w w' (hBOne + hMonoParams) (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact related_mul2 hx (related_inv2 hy)

lemma related_pow {B : ℕ} {x x' : Γ} (n : ℕ) (hx : R L w w' B x x') :
    R L w w' (n * B) (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using (related_one : R L w w' 0 1 1)
  | succ n ih => rw [pow_succ, pow_succ, Nat.succ_mul]; exact related_mul2 ih hx

lemma related_eq_zero_iff {B : ℕ} {x x' : Γ} (hx : R L w w' B x x') : x = 0 ↔ x' = 0 := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  · simp [bounded_product_ne_zero hg]

lemma related_le_iff (hA : AgreeOnBoundedProducts L w w') {hBOne hMonoParams : ℕ} (hB : hBOne + hMonoParams ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' hBOne x x') (hy : R L w w' hMonoParams y y') : x ≤ y ↔ x' ≤ y' := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨g, hg, rfl, rfl⟩
  · simp
  rcases hy with ⟨rfl, rfl⟩ | ⟨h, hh, rfl, rfl⟩
  · simp [bounded_product_ne_zero hg]
  have h0 := bounded_product_ne_zero hh
  have key := hA (g * h⁻¹) (bounded_products_subset_comparisons hB (mul_mem_bounded_products hg (inv_mem_bounded_products hh)))
  rw [← div_eq_mul_inv, map_div₀, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr h0)),
    div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w').mpr h0))] at key
  exact key

lemma related_lt_iff (hA : AgreeOnBoundedProducts L w w') {hBOne hMonoParams : ℕ} (hB : hBOne + hMonoParams ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' hBOne x x') (hy : R L w w' hMonoParams y y') : x < y ↔ x' < y' := by
  rw [← not_le, ← not_le, related_le_iff hA (by omega) hy hx]

lemma radius_eq (hA : AgreeOnBoundedProducts L w w') {hBOne hMonoParams : ℕ} (hB : hBOne + hMonoParams ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' hBOne x x') (hy : R L w w' hMonoParams y y') : x = y ↔ x' = y' := by
  rw [le_antisymm_iff, le_antisymm_iff, related_le_iff hA hB hx hy, related_le_iff hA (by omega) hy hx]

lemma related_max_of_le_iff {B : ℕ} {x x' y y' : Γ} (hxy : x ≤ y ↔ x' ≤ y')
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') := by
  by_cases h : x ≤ y
  · rw [max_eq_right h, max_eq_right (hxy.mp h)]; exact hy
  · have h' : ¬ x' ≤ y' := fun h' => h (hxy.mpr h')
    rw [max_eq_left (le_of_not_ge h), max_eq_left (le_of_not_ge h')]; exact hx

lemma related_max (hA : AgreeOnBoundedProducts L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (max x y) (max x' y') :=
  related_max_of_le_iff (related_le_iff hA hB hx hy) hx hy

lemma related_min (hA : AgreeOnBoundedProducts L w w') {B : ℕ} (hB : B + B ≤ 400) {x x' y y' : Γ}
    (hx : R L w w' B x x') (hy : R L w w' B y y') : R L w w' B (min x y) (min x' y') := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left ((related_le_iff hA hB hx hy).mp h)]; exact hx
  · have h' : ¬ x' ≤ y' := fun h' => h ((related_le_iff hA hB hx hy).mpr h')
    rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]; exact hy

lemma related_finite_sup (hA : AgreeOnBoundedProducts L w w') {B : ℕ} (hB : B + B ≤ 400) {ι : Type} [Fintype ι] [Nonempty ι]
    (f f' : ι → Γ) (hf : ∀ c, R L w w' B (f c) (f' c)) :
    R L w w' B (Finset.univ.sup f) (Finset.univ.sup f') := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  have hle : ∀ d, f' d ≤ f' c := fun d =>
    (related_le_iff hA hB (hf d) (hf c)).mp (hc ▸ Finset.le_sup (Finset.mem_univ d))
  have hc' : Finset.univ.sup f' = f' c :=
    le_antisymm (Finset.sup_le fun d _ => hle d) (Finset.le_sup (Finset.mem_univ c))
  rw [hc, hc']; exact hf c

lemma related_ite {B : ℕ} {p p' : Prop} [Decidable p] [Decidable p'] (hp : p ↔ p') {a a' b b' : Γ}
    (ha : R L w w' B a a') (hb : R L w w' B b b') :
    R L w w' B (if p then a else b) (if p' then a' else b') := by
  by_cases h : p
  · simp only [h, hp.mp h, ↓reduceIte]; exact ha
  · have h' : ¬ p' := fun h' => h (hp.mpr h')
    simp only [h, h', ↓reduceIte]; exact hb

lemma related_prod_fin_four {B : ℕ} (f f' : Fin 4 → Γ) (hf : ∀ i, R L w w' B (f i) (f' i)) :
    R L w w' (B + B + B + B) (∏ i, f i) (∏ i, f' i) := by
  rw [Fin.prod_univ_four, Fin.prod_univ_four]
  exact related_mul2 (related_mul2 (related_mul2 (hf 0) (hf 1)) (hf 2)) (hf 3)

lemma choose_eq_of_pointwise_iff2 {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a ↔ Q a) (h : ∃ a, P a)
    (h' : ∃ a, Q a) : h.choose = h'.choose := by
  have : P = Q := funext fun a => propext (hPQ a)
  subst this; rfl

section ValuationEstimates2

variable {K : Type} [Field K] [Algebra K F]

def ContainsComparisonValues (D : Derivation K F F) (δ : F → F) (L : List F) (v : Fin 4 → F) : Prop :=
  ∀ i j k, v i ∈ L ∧ v i + v j ∈ L ∧ logDeriv2 D (v i / v j) ∈ L ∧ halfSymbol D δ (v i / v k) (v j / v k) ∈ L

variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}

lemma ContainsComparisonValues.comp {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) (f : Fin 4 → Fin 4) : ContainsComparisonValues D δ L (v ∘ f) :=
  fun i j k => hWitness (f i) (f j) (f k)

lemma ContainsComparisonValues.permutePairing {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) (i : Fin 3) : ContainsComparisonValues D δ L (permutePairing i v) :=
  hWitness.comp (Equiv.swap 1 i.succ)

omit [Field F] in
lemma swap_pairs_eq_comp3 (v : Fin 4 → F) : swapPairs3 v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

lemma ContainsComparisonValues.swapPairs3 {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) : ContainsComparisonValues D δ L (swapPairs3 v) := by
  rw [swap_pairs_eq_comp3]; exact hWitness.comp _

variable (hA : AgreeOnBoundedProducts L w w') {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v)
include hA hWitness

lemma related_coordinate_sup : R L w w' 1 (n746359 w v) (n746359 w' v) := by
  unfold n746359; exact related_finite_sup hA (by norm_num) _ _ fun i => related_of_mem_list (hWitness i i i).1

lemma related_normalized_minor (i j : Fin 4) : R L w w' 11 (pp D w v i j) (pp D w' v i j) := by
  unfold pp; simp only [map_mul, map_pow]
  exact related_mono (by norm_num) (related_div (related_mul2 (related_mul2 (related_of_mem_list (hWitness i j i).1) (related_of_mem_list (hWitness j i i).1))
    (related_pow 7 (related_of_mem_list (hWitness i j i).2.2.1))) (related_pow 2 (related_coordinate_sup hA hWitness)))

lemma related_normalized_minor_sup : R L w w' 11 (f670928 D w v) (f670928 D w' v) := by
  unfold f670928; exact related_finite_sup hA (by norm_num) _ _ fun c => related_normalized_minor hA hWitness c.1 c.2

lemma related_pairing_max : R L w w' 11 (o153732 D w v) (o153732 D w' v) := by
  unfold o153732; exact related_max hA (by norm_num) (related_normalized_minor hA hWitness 0 1) (related_normalized_minor hA hWitness 2 3)

lemma related_normalized_half_symbol : R L w w' 15 (normalizedRankWeight D w δ v) (normalizedRankWeight D w' δ v) := by
  unfold normalizedRankWeight; simp only [map_mul, map_pow, map_prod]
  exact related_mono (by norm_num) (related_div (related_mul2 (related_prod_fin_four _ _ fun i => related_of_mem_list (hWitness i i i).1)
    (related_pow 7 (related_of_mem_list (hWitness 1 2 3).2.2.2))) (related_pow 4 (related_coordinate_sup hA hWitness)))

lemma related_pair_scale_ratio : R L w w' 2 (pairMaxRatio w v) (pairMaxRatio w' v) := by
  unfold pairMaxRatio
  exact related_mono (by norm_num) (related_div (related_min hA (by norm_num)
    (related_max hA (by norm_num) (related_of_mem_list (hWitness 0 0 0).1) (related_of_mem_list (hWitness 1 1 1).1))
    (related_max hA (by norm_num) (related_of_mem_list (hWitness 2 2 2).1) (related_of_mem_list (hWitness 3 3 3).1))) (related_coordinate_sup hA hWitness))

lemma controlled_approx_iff2 : LocalConfiguration D w v ↔ LocalConfiguration D w' v := by
  unfold LocalConfiguration
  rw [related_lt_iff hA (by norm_num) (related_pairing_max hA hWitness) (related_normalized_minor_sup hA hWitness),
    related_lt_iff hA (by norm_num) (related_of_mem_list (hWitness 0 1 0).2.1) (related_of_mem_list (hWitness 1 1 1).1),
    related_lt_iff hA (by norm_num) (related_of_mem_list (hWitness 0 1 0).2.1) (related_of_mem_list (hWitness 3 3 3).1)]

lemma related_pairing_symbol_value (hj : scaledPairSumHalfSymbol D δ v ∈ L) : R L w w' 15 (symbolOrMinorSize D w δ v) (symbolOrMinorSize D w' δ v) := by
  unfold symbolOrMinorSize
  refine related_ite (controlled_approx_iff2 hA hWitness) ?_ (related_ite (radius_eq hA (by norm_num) (related_of_mem_list (hWitness 0 0 0).1)
    (related_coordinate_sup hA hWitness)) (related_normalized_half_symbol hA hWitness) (related_normalized_half_symbol hA hWitness.swapPairs3))
  simp only [map_mul, map_pow, map_prod]
  exact related_mono (by norm_num) (related_mul2 (related_mul2 (related_prod_fin_four _ _ fun i => related_of_mem_list (hWitness i i i).1)
    (related_pow 7 (related_of_mem_list hj))) (related_pow 3 (related_coordinate_sup hA hWitness)))

end ValuationEstimates2

lemma related_max_four_of_comparisons {L : List F} {w w' : Valuation F Γ} {B : ℕ} {a1 a2 a3 hMulLeftLe valuation_second_log_deriv_diff_eq_one b2 first_index_card_le_two_pow_T first_construction_cost_le_size : Γ}
    (r1 : R L w w' B a1 valuation_second_log_deriv_diff_eq_one) (r2 : R L w w' B a2 b2) (hImageEq2 : R L w w' B a3 first_index_card_le_two_pow_T)
    (evalFour : R L w w' B hMulLeftLe first_construction_cost_le_size) (h12 : a1 ≤ a2 ↔ valuation_second_log_deriv_diff_eq_one ≤ b2) (hThreeLtFour : a3 ≤ hMulLeftLe ↔ first_index_card_le_two_pow_T ≤ first_construction_cost_le_size)
    (h13 : a1 ≤ a3 ↔ valuation_second_log_deriv_diff_eq_one ≤ first_index_card_le_two_pow_T) (hFour : a1 ≤ hMulLeftLe ↔ valuation_second_log_deriv_diff_eq_one ≤ first_construction_cost_le_size) (h23 : a2 ≤ a3 ↔ b2 ≤ first_index_card_le_two_pow_T)
    (hTwentyFour : a2 ≤ hMulLeftLe ↔ b2 ≤ first_construction_cost_le_size) :
    R L w w' B (max (max a1 a2) (max a3 hMulLeftLe)) (max (max valuation_second_log_deriv_diff_eq_one b2) (max first_index_card_le_two_pow_T first_construction_cost_le_size)) := by
  refine related_max_of_le_iff ?_ (related_max_of_le_iff h12 r1 r2) (related_max_of_le_iff hThreeLtFour hImageEq2 evalFour)
  have hBlockUpperRight : (max a1 a2 = a2 ∧ max valuation_second_log_deriv_diff_eq_one b2 = b2) ∨ (max a1 a2 = a1 ∧ max valuation_second_log_deriv_diff_eq_one b2 = valuation_second_log_deriv_diff_eq_one) := by
    by_cases c : a1 ≤ a2
    · exact Or.inl ⟨max_eq_right c, max_eq_right (h12.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (h12.mpr h))⟩
  have hMaxCases : (max a3 hMulLeftLe = hMulLeftLe ∧ max first_index_card_le_two_pow_T first_construction_cost_le_size = first_construction_cost_le_size) ∨ (max a3 hMulLeftLe = a3 ∧ max first_index_card_le_two_pow_T first_construction_cost_le_size = first_index_card_le_two_pow_T) := by
    by_cases c : a3 ≤ hMulLeftLe
    · exact Or.inl ⟨max_eq_right c, max_eq_right (hThreeLtFour.mp c)⟩
    · exact Or.inr ⟨max_eq_left (le_of_not_ge c), max_eq_left (le_of_not_ge fun h => c (hThreeLtFour.mpr h))⟩
  rcases hBlockUpperRight with ⟨h1, hFirst⟩ | ⟨h1, hFirst⟩ <;> rcases hMaxCases with ⟨h3, hTLe⟩ | ⟨h3, hTLe⟩ <;>
    rw [h1, hFirst, h3, hTLe] <;> assumption

lemma seventh_power_bound_iff_eighth (T E S J : Γ) :
    (T ^ 7 * E ^ 2 / S ^ 5) ^ 7 ≤ (S * E) ^ 6 * J ^ 8 ↔ T ^ 49 * E ^ 8 / S ^ 41 ≤ J ^ 8 := by
  by_cases hE : E = 0
  · subst hE; simp
  by_cases hS : S = 0
  · subst hS; simp
  rw [div_pow, div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hS))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (pow_ne_zero _ hS))]
  have e1 : (T ^ 7 * E ^ 2) ^ 7 = T ^ 49 * E ^ 8 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  have e2 : (S * E) ^ 6 * J ^ 8 * (S ^ 5) ^ 7 = J ^ 8 * S ^ 41 * E ^ 6 := by
    rw [mul_pow, ← pow_mul, show S ^ 41 = S ^ 6 * S ^ (5 * 7) by rw [← pow_add]]
    ac_rfl
  rw [e1, e2, mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 6 hE))]

lemma mixed_power_le_fourteenth_iff (P J : Γ) : P ^ 6 * J ^ 8 ≤ J ^ 14 ↔ (J = 0 ∨ P ≤ J) := by
  by_cases hIndexJ : J = 0
  · subst hIndexJ; simp
  rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add],
    mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.mpr (pow_ne_zero 8 hIndexJ)),
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]
  simp [hIndexJ]

lemma seventh_le_fourteenth_iff (B J : Γ) : B ^ 7 ≤ J ^ 14 ↔ B ≤ J ^ 2 := by
  rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)]

lemma seventh_pow_le_iff (A B : Γ) : A ^ 7 ≤ B ^ 7 ↔ A ≤ B := pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

section WeightedCutAveraging

variable {K : Type} [Field K] [Algebra K F]
variable {D : Derivation K F F} {δ q : F → F} {L : List F} {w w' : Valuation F Γ}
variable (hA : AgreeOnBoundedProducts L w w')
include hA

lemma related_pairing_radius {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) (hj : scaledPairSumHalfSymbol D δ v ∈ L) :
    R L w w' 322 (localValuationBound D w δ v) (localValuationBound D w' δ v) := by
  have hE := related_normalized_minor_sup hA hWitness
  have hN := related_pairing_max hA hWitness
  have hS := related_pair_scale_ratio hA hWitness
  have hIndexJ := related_pairing_symbol_value hA hWitness hj
  have hT := related_div (related_of_mem_list (w := w) (w' := w') (hWitness 0 1 0).2.1) (related_coordinate_sup hA hWitness)
  have hB := related_div (related_mul2 (related_pow 7 hT) (related_pow 2 hE)) (related_pow 5 hS)
  have hSE := related_mul2 hS hE
  have hQ := related_div (related_mul2 (related_pow 49 hT) (related_pow 8 hE)) (related_pow 41 hS)
  unfold localValuationBound
  refine related_max_four_of_comparisons (related_mono (by norm_num) (related_pow 7 (related_mul2 hE hN))) (related_mono (by norm_num) (related_pow 7 hB))
    (related_mono (by norm_num) (related_mul2 (related_pow 6 hSE) (related_pow 8 hIndexJ))) (related_mono (by norm_num) (related_pow 14 hIndexJ))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [seventh_pow_le_iff, seventh_pow_le_iff]; exact related_le_iff hA (by norm_num) (related_mul2 hE hN) hB
  · rw [mixed_power_le_fourteenth_iff, mixed_power_le_fourteenth_iff]; exact or_congr (related_eq_zero_iff hIndexJ) (related_le_iff hA (by norm_num) hSE hIndexJ)
  · exact related_le_iff hA (by norm_num) (related_pow 7 (related_mul2 hE hN)) (related_mul2 (related_pow 6 hSE) (related_pow 8 hIndexJ))
  · exact related_le_iff hA (by norm_num) (related_pow 7 (related_mul2 hE hN)) (related_pow 14 hIndexJ)
  · rw [seventh_power_bound_iff_eighth, seventh_power_bound_iff_eighth]; exact related_le_iff hA (by norm_num) hQ (related_pow 8 hIndexJ)
  · rw [seventh_le_fourteenth_iff, seventh_le_fourteenth_iff]; exact related_le_iff hA (by norm_num) hB (related_pow 2 hIndexJ)

lemma has_submaximal_pairing_iff {u : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L u) : HasSubmaximalPairing D w u ↔ HasSubmaximalPairing D w' u := by
  unfold HasSubmaximalPairing
  exact exists_congr fun i => related_lt_iff hA (by norm_num) (related_pairing_max hA (hWitness.permutePairing i)) (related_normalized_minor_sup hA hWitness)

lemma related_total_radius {u : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L u) (hj : ∀ i, scaledPairSumHalfSymbol D δ (permutePairing i u) ∈ L) :
    R L w w' 322 (pairingGrowth D w δ u) (pairingGrowth D w' δ u) := by
  unfold pairingGrowth
  by_cases h : HasSubmaximalPairing D w u
  · have h' := (has_submaximal_pairing_iff hA hWitness).mp h
    rw [dif_pos h, dif_pos h',
      choose_eq_of_pointwise_iff2 (fun i => related_lt_iff hA (by norm_num) (related_pairing_max hA (hWitness.permutePairing i)) (related_normalized_minor_sup hA hWitness)) h h']
    exact related_pairing_radius hA (hWitness.permutePairing _) (hj _)
  · have h' : ¬ HasSubmaximalPairing D w' u := fun h' => h ((has_submaximal_pairing_iff hA hWitness).mpr h')
    rw [dif_neg h, dif_neg h']
    exact related_mono (by norm_num) (related_pow 14 (related_max hA (by norm_num)
      (related_mono (by norm_num : 11 ≤ 15) (related_normalized_minor_sup hA hWitness))
      (related_finite_sup hA (by norm_num) _ _ fun k => related_normalized_half_symbol hA (hWitness.comp (Equiv.swap 0 k)))))

lemma admissible_auxiliary_value_iff {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) (E : F) :
    IsAdmissibleAuxiliaryValue D w δ q v E ↔ IsAdmissibleAuxiliaryValue D w' δ q v E := by
  have h2 : ∀ i, (LocalConfiguration D w (permutePairing i v) ↔ LocalConfiguration D w' (permutePairing i v)) :=
    fun i => controlled_approx_iff2 hA (hWitness.permutePairing i)
  unfold IsAdmissibleAuxiliaryValue
  rw [controlled_approx_iff2 hA hWitness, radius_eq hA (by norm_num) (related_of_mem_list (hWitness 0 0 0).1) (related_coordinate_sup hA hWitness),
    related_lt_iff hA (by norm_num) (related_of_mem_list (hWitness 0 0 0).1) (related_coordinate_sup hA hWitness),
    radius_eq hA (by norm_num) (related_of_mem_list (hWitness 2 2 2).1) (related_coordinate_sup hA hWitness),
    radius_eq hA (by norm_num) (related_of_mem_list (hWitness 3 3 3).1) (related_coordinate_sup hA hWitness)]
  simp only [h2]

omit hA in
lemma related_admissible_value {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) {E : F} (hE : IsAdmissibleAuxiliaryValue D w δ q v E)
    (hm : ∀ x ∈ auxiliaryComparisonValues D δ q v, x ∈ L) : R L w w' 2 (w E) (w' E) := by
  rcases hE with ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, -, -, rfl⟩⟩
  · simp only [map_div₀]
    exact related_mono (by norm_num) (related_div (related_of_mem_list (hm _ (by simp [auxiliaryComparisonValues]))) (related_of_mem_list (hWitness 0 0 0).1))
  · simp only [map_div₀]
    exact related_mono (by norm_num) (related_div (related_of_mem_list (hm _ (by simp [auxiliaryComparisonValues]))) (related_of_mem_list (hWitness 0 0 0).1))
  · exact related_mono (by norm_num) (related_of_mem_list (hm _ (by simp [auxiliaryComparisonValues])))

omit hA in
lemma related_nu {v : Fin 4 → F} (hWitness : ContainsComparisonValues D δ L v) {E : F} (hE : R L w w' 2 (w E) (w' E)) :
    R L w w' 161 (nu2 w v E) (nu2 w' v E) := by
  unfold nu2; simp only [map_pow, map_div₀, map_mul, map_prod]
  exact related_mono (by norm_num) (related_pow 7 (related_div (related_mul2 (related_pow 2 (related_prod_fin_four _ _ fun i =>
    related_of_mem_list (hWitness i i i).1)) (related_pow 7 hE)) (related_of_mem_list (hWitness 0 0 0).1)))

end WeightedCutAveraging

section Final

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

lemma coord_max_ne_zero (w : Valuation F Γ) {v : Fin 4 → F} (hNz2 : ∀ i, v i ≠ 0) : n746359 w v ≠ 0 := by
  intro h
  have := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  change w (v 0) ≤ n746359 w v at this
  rw [h] at this
  exact (Valuation.ne_zero_iff w).mpr (hNz2 0) (le_zero_iff.mp this)

lemma pair_max_ne_zero_of_deriv_ne_zero (w : Valuation F Γ) {v : Fin 4 → F} (hNz2 : ∀ i, v i ≠ 0)
    (hm : ∃ i j, D (v i / v j) ≠ 0) : f670928 D w v ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hm
  have hpp : pp D w v i j ≠ 0 := by
    unfold pp
    have hom : logDeriv2 D (v i / v j) ≠ 0 := div_ne_zero hij (div_ne_zero (hNz2 i) (hNz2 j))
    refine div_ne_zero ?_ (pow_ne_zero _ (coord_max_ne_zero w hNz2))
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hNz2 i) (hNz2 j)) (pow_ne_zero _ hom)
  intro h
  apply hpp
  apply le_zero_iff.mp
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))

lemma total_radius_ne_zero (w : Valuation F Γ) {u : Fin 4 → F} (hu : NondegenerateSolution D u) : pairingGrowth D w δ u ≠ 0 := by
  unfold pairingGrowth
  split_ifs with h
  · set s := Equiv.swap (1 : Fin 4) h.choose.succ
    have hNz2 : ∀ i, permutePairing h.choose u i ≠ 0 := fun i => hu.ne _
    have hm : ∃ i j, D (permutePairing h.choose u i / permutePairing h.choose u j) ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
      exact ⟨s i, s j, by simpa [permutePairing, s] using hij⟩
    have hPair2 : permutePairing h.choose u 0 + permutePairing h.choose u 1 ≠ 0 :=
      hu.off _ _ (s.injective.ne (by decide))
    have p : ∀ i, 0 < w (permutePairing h.choose u i) :=
      fun i => pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (hNz2 i))
    have hS : pairMaxRatio w (permutePairing h.choose u) ≠ 0 := by
      unfold pairMaxRatio
      exact div_ne_zero (lt_min (lt_of_lt_of_le (p 0) (le_max_left _ _))
        (lt_of_lt_of_le (p 2) (le_max_left _ _))).ne' (coord_max_ne_zero w hNz2)
    have hX : ((w (permutePairing h.choose u 0 + permutePairing h.choose u 1) / n746359 w (permutePairing h.choose u)) ^ 7 *
        f670928 D w (permutePairing h.choose u) ^ 2 / pairMaxRatio w (permutePairing h.choose u) ^ 5) ^ 7 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
        ((Valuation.ne_zero_iff w).mpr hPair2) (coord_max_ne_zero w hNz2))) (pow_ne_zero _ (pair_max_ne_zero_of_deriv_ne_zero w hNz2 hm)))
        (pow_ne_zero _ hS))
    unfold localValuationBound
    exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr hX)
      (le_trans (le_max_right _ _) (le_max_left _ _))).ne'
  · exact pow_ne_zero _ (lt_of_lt_of_le (pos_iff_ne_zero.mpr (pair_max_ne_zero_of_deriv_ne_zero w hu.ne hu.exists_nondegenerate_index))
      (le_max_left _ _)).ne'

omit [Field F] in
lemma mem_ofFn' {n : ℕ} (f : Fin n → F) (i : Fin n) : f i ∈ List.ofFn f := by
  simp

lemma cone_generators_contain_basic_data (u : Fin 4 → F) : ContainsComparisonValues D δ (comparisonList D δ u) u := by
  intro i j k
  unfold comparisonList
  refine ⟨List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (mem_ofFn' u i))), ?_, ?_, ?_⟩ <;>
    refine List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩))
  · exact List.mem_append_left _ (List.mem_append_left _ (mem_ofFn' _ j))
  · exact List.mem_append_left _ (List.mem_append_right _ (mem_ofFn' _ j))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, mem_ofFn' _ k⟩)

lemma pair_sum_symbol_mem_cone_generators (u : Fin 4 → F) (i : Fin 3) : scaledPairSumHalfSymbol D δ (permutePairing i u) ∈ comparisonList D δ u :=
  List.mem_append_right _ (mem_ofFn' (fun i => scaledPairSumHalfSymbol D δ (permutePairing i u)) i)

lemma comparison_products_subset_append (L M : List F) : boundedLaurentProducts 400 L ⊆ boundedLaurentProducts 400 (L ++ M) := by
  rintro g ⟨e, hb, rfl⟩
  refine ⟨fun j => if h : j.1 < L.length then e ⟨j.1, h⟩ else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact hb _
    · simp
  · let f : ℕ → F := fun j => if h : j < L.length then L.get ⟨j, h⟩ ^ e ⟨j, h⟩ else 1
    have h1 : ∏ i, L.get i ^ e i = ∏ i : Fin L.length, f i :=
      Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    have h2 : ∏ j : Fin (L ++ M).length, (L ++ M).get j ^
        (if h : j.1 < L.length then e ⟨j.1, h⟩ else 0) = ∏ j : Fin (L ++ M).length, f j :=
      Finset.prod_congr rfl fun j _ => by
        by_cases hj : j.1 < L.length
        · simp [f, hj, List.getElem_append_left hj]
        · simp [f, hj]
    rw [h1, h2, Fin.prod_univ_eq_prod_range f, Fin.prod_univ_eq_prod_range f]
    exact Finset.prod_subset (Finset.range_subset_range.mpr (by simp))
      fun x _ hx => by simp [f, Finset.mem_range.not.mp hx]

end Final

section AuxLemmas8

variable {K : Type} [Field K] [Algebra K F] {D : Derivation K F F} {δ q : F → F}

abbrev allComparisonValues (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) : List F :=
  comparisonList D δ u ++ (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap
    fun σ => auxiliaryComparisonValues D δ q (u ∘ σ)

lemma auxiliary_value_common_representative {u : Fin 4 → F} {w w' : Valuation F Γ} (hA : AgreeOnBoundedProducts (allComparisonValues D δ q u) w w') (k : Fin 4) :
    (to_absolute_value_apply D w δ q u k = 0 ∧ to_absolute_value_apply D w' δ q u k = 0) ∨
      ∃ g ∈ extendedComparisonSet D δ q u, to_absolute_value_apply D w δ q u k = w g ∧ to_absolute_value_apply D w' δ q u k = w' g := by
  have hWitness : ContainsComparisonValues D δ (allComparisonValues D δ q u) u := fun i j k =>
    let h := cone_generators_contain_basic_data (D := D) (δ := δ) u i j k
    ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2.1, List.mem_append_left _ h.2.2.1,
      List.mem_append_left _ h.2.2.2⟩
  have hm : ∀ (σ : Equiv.Perm (Fin 4)), ∀ x ∈ auxiliaryComparisonValues D δ q (u ∘ σ), x ∈ allComparisonValues D δ q u :=
    fun σ x hx => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨⇑σ, by simp, hx⟩)
  have hP : ∀ c : Equiv.Perm (Fin 4) × F, (c.1 0 = k ∧ IsAdmissibleAuxiliaryValue D w δ q (u ∘ c.1) c.2) ↔
      (c.1 0 = k ∧ IsAdmissibleAuxiliaryValue D w' δ q (u ∘ c.1) c.2) :=
    fun c => and_congr_right' (admissible_auxiliary_value_iff hA (hWitness.comp c.1) c.2)
  have hR : R (allComparisonValues D δ q u) w w' 161 (to_absolute_value_apply D w δ q u k) (to_absolute_value_apply D w' δ q u k) := by
    unfold to_absolute_value_apply
    by_cases h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ IsAdmissibleAuxiliaryValue D w δ q (u ∘ c.1) c.2
    · have h' := (exists_congr hP).mp h
      rw [dif_pos h, dif_pos h', ← choose_eq_of_pointwise_iff2 hP h h']
      exact related_nu (hWitness.comp _) (related_admissible_value (hWitness.comp _) h.choose_spec.2 (hm _))
    · rw [dif_neg h, dif_neg (fun h' => h ((exists_congr hP).mpr h'))]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hR with h0 | ⟨g, hg, h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨g, bounded_products_subset_comparisons (by norm_num) hg, h1, h2⟩

end AuxLemmas8

end equivalent_valuations_agree

open equivalent_valuations_agree in
theorem equivalent_valuations_agree : ComparisonSetRepresentations := by
  intro K F _ _ _ _ _ D u hu w w' δ q
  refine ⟨fun hA => ?_, comparison_products_subset_append _ _, fun hA k => auxiliary_value_common_representative hA k⟩
  obtain ⟨g, hg, h1, h2⟩ := (related_total_radius (L := comparisonList D δ u) hA (cone_generators_contain_basic_data u) (pair_sum_symbol_mem_cone_generators u)).resolve_left
    fun h => total_radius_ne_zero w hu h.1
  exact ⟨g, bounded_products_subset_comparisons (by norm_num) hg, h1, h2⟩

end ArithmeticCore.DiophantineExamples
