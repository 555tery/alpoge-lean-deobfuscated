/- Reading edition
Combines valuation estimates for transformed coordinates, differential minors and
auxiliary expressions to establish nonnegative orders for the box quantities at qualifying
finite places.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField


namespace box_integrality


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_dim_neg_valuation_order3 {x : Γ} (hx : x ≠ 0) : x = mk (size2 x) (-secondaryOrder x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, size2, secondaryOrder, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem exists_mk_eq_of_ne_zero2 {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_mk_dim_neg_valuation_order3 hx⟩

theorem dim_mk (r : ℝ) (n : ℤ) : size2 (mk r n) = r := by
  simp [size2, mk]

theorem valuation_order_mk (r : ℝ) (n : ℤ) : secondaryOrder (mk r n) = -n := by
  simp [secondaryOrder, mk]

theorem mk_ne_zero3 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mk_iff2 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem mk_mul_mk2 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem one_eq_mk_zero_zero3 : (1 : Γ) = mk 0 0 := rfl

theorem dim_and_order_mul3 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y ∧ secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero2 hx
  obtain ⟨r', n', rfl⟩ := exists_mk_eq_of_ne_zero2 hy
  rw [mk_mul_mk2]
  refine ⟨by simp [dim_mk], ?_⟩
  simp only [valuation_order_mk]
  ring

theorem lt_of_zero_or_dim_lt4 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ size2 x < size2 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero2 hx
    obtain ⟨r', n', rfl⟩ := exists_mk_eq_of_ne_zero2 hy
    simp only [dim_mk] at h
    exact mk_lt_mk_iff.mpr (Or.inl h)

theorem le_one_iff_order_nonneg_of_dim_zero {x : Γ} (hx : x ≠ 0) (h : size2 x = 0) : x ≤ 1 ↔ 0 ≤ secondaryOrder x := by
  obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero2 hx
  simp only [dim_mk] at h
  subst h
  rw [one_eq_mk_zero_zero3, mk_le_mk_iff2, valuation_order_mk]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure BoxIntegralityHypotheses {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  quadrilateralBound_spec : z ^ 8 = -1
  presentedSubmodule : NondegenerateSolution D a
  isPlace : HasBalancedPairMaxima K a
  place : IsGeometricValuation K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  hOrderAgree : ∀ g ∈ pairing_radical_bound D δ a (algebraMap K F z), secondaryOrder (w g) = secondaryOrder (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def AdmissibleTransformation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = kleinFourPermute k (reorderCoordinates ζ i a)

def OrderCompatibleAt {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  secondaryOrder (w g) = secondaryOrder (u g) ∧ (u g ≤ 1 → 0 ≤ secondaryOrder (w g))

theorem exists_zero_factor_of_zpow_prod_zero {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra hNonzero
    exact zpow_ne_zero _ hNonzero hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem prod_zpow_single_one2 {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem bounded_products_closure {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ boundedLaurentProducts 1 L) ∧ (1 : F) ∈ boundedLaurentProducts 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ boundedLaurentProducts N L → h ∈ boundedLaurentProducts M L → g * h ∈ boundedLaurentProducts (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ boundedLaurentProducts N L → g⁻¹ ∈ boundedLaurentProducts N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ boundedLaurentProducts N L → g ∈ boundedLaurentProducts M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (prod_zpow_single_one2 L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, hExpLe8⟩ := exists_zero_factor_of_zpow_prod_zero L e h1
          exact ⟨i, hi, Or.inl hExpLe8⟩
        · obtain ⟨i, hi, hExpLe8⟩ := exists_zero_factor_of_zpow_prod_zero L f h1
          exact ⟨i, hi, Or.inr hExpLe8⟩
      obtain ⟨i, hi, hExpLe8⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases hExpLe8 with hExpLe8 | hExpLe8
        · have := he i
          have := Int.one_le_abs hExpLe8
          linarith
        · have := hf i
          have := Int.one_le_abs hExpLe8
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [prod_zpow_single_one2, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra hNonzero
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ hNonzero])))
          have hfNeZero2 : f i = 0 := by
            by_contra hNonzero
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ hNonzero])))
          rw [he0, hfNeZero2]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem reindex_eq_perm {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, kleinFourPermute k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [kleinFourPermute]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [kleinFourPermute, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [kleinFourPermute, swapPairs3, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [kleinFourPermute, Equiv.swap_apply_def]⟩

theorem weighted_block_eq_pow_mul_perm {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, reorderCoordinates ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [reorderCoordinates]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [reorderCoordinates, Equiv.swap_apply_def]⟩

theorem reindex_comp2 {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', kleinFourPermute k (kleinFourPermute k' x) = kleinFourPermute k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [kleinFourPermute, swapPairs3] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [kleinFourPermute, swapPairs3] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [kleinFourPermute, swapPairs3] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [kleinFourPermute, swapPairs3] <;> done)

theorem reindex_preserves_octic_eq {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    kleinFourPermute k x 0 ^ 8 + kleinFourPermute k x 3 ^ 8 = kleinFourPermute k x 1 ^ 8 + kleinFourPermute k x 2 ^ 8 := by
  fin_cases k <;> simp [kleinFourPermute, swapPairs3] <;>
    first | linear_combination h | linear_combination -h

theorem weighted_block_preserves_octic_eq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    reorderCoordinates ζ i a 0 ^ 8 + reorderCoordinates ζ i a 3 ^ 8 = reorderCoordinates ζ i a 1 ^ 8 +
        reorderCoordinates ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [reorderCoordinates]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem transformed_tuple_properties {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    AdmissibleTransformation a ζ a ∧ (∀ q, AdmissibleTransformation a ζ (selectedColumn a ζ q)) ∧ (∀ b k,
        AdmissibleTransformation a ζ b → AdmissibleTransformation a ζ (kleinFourPermute k b)) ∧
    (∀ b, AdmissibleTransformation a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, AdmissibleTransformation a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [kleinFourPermute, reorderCoordinates]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [selectedColumn, homogeneous_vanish_of_generic, kleinFourPermute]⟩
    · exact ⟨i, 2, by simp [selectedColumn, homogeneous_vanish_of_generic, kleinFourPermute]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := reindex_comp2 k k' (reorderCoordinates ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := reindex_eq_perm (F := F) k
    obtain ⟨σ, e, he⟩ := weighted_block_eq_pow_mul_perm a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact reindex_preserves_octic_eq k _ (weighted_block_preserves_octic_eq a ζ i hz ha)

theorem cone_generators_membership {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ comparisonList D δ a ζ ∧ (∀ j, a j ∈ comparisonList D δ a ζ) ∧ (∀ p q, derivativeBracket D a p q ∈ comparisonList D δ a ζ) ∧
    ∀ b, AdmissibleTransformation a ζ b → octicDifference b ∈ comparisonList D δ a ζ ∧ weightedSymbol D δ b ∈ comparisonList D δ a ζ ∧
      firstChartExpression D δ b ∈ comparisonList D δ a ζ ∧ secondChartExpression D δ b ∈ comparisonList D δ a ζ ∧
      secondChartExpression D δ ![b 0, b 2, b 1, b 3] ∈ comparisonList D δ a ζ ∧ ∀ m, m768693 D δ b m ∈ comparisonList D δ a ζ := by
  refine ⟨by simp [comparisonList], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [comparisonList, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [comparisonList, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [comparisonList, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem minor_le_sq_of_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (derivativeBracket D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [derivativeBracket, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have hqLower : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have hLabelBound : derivativeBracket D b i j = b i ^ 2 * D q := by
      simp only [derivativeBracket, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [hLabelBound, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q hqLower)
      _ = u (b i) ^ 2 := mul_one _

theorem minor_le_sq_of_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (derivativeBracket D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (minor_le_sq_of_le D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : derivativeBracket D b i j = -derivativeBracket D b j i := by simp only [derivativeBracket]; ring
    rw [hs, Valuation.map_neg]
    exact (minor_le_sq_of_le D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem det_expand_by_minors {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D b c k = c (k.succAbove 2) * derivativeBracket D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * derivativeBracket D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * derivativeBracket D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem minor_det_and_octic_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (derivativeBracket D b i j) ≤ μ ^ 2) ∧ (∀ k, u (deletedRowDerivativeMinor D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (octicDifference b) ≤ μ ^ 8 := by
  have hLabelBound := minor_le_sq_of_uniform_bound D u b μ reg hb
  refine ⟨hLabelBound, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * derivativeBracket D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (derivativeBracket D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (hLabelBound p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [det_expand_by_minors]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [octicDifference]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem valuation_le_one_of_mul_eq {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem valuation_mul_le {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem valuation_pow_le {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem aux_minor_le_cube {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (deletedRowDerivativeMinor D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (m768693 D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold m768693
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem aux_bounds_at_max_coords {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (hNonzero : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (firstChartExpression D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (secondChartExpression D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (weightedSymbol D δ b) ≤ 1) := by
  obtain ⟨hLabelBound, hMin2, hbe⟩ := minor_det_and_octic_bounds D u δ b μ reg del hb
  have hmi := aux_minor_le_cube D u δ b μ h2 hMin2
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun imported_bound_spec => ?_⟩
  · refine valuation_le_one_of_mul_eq u (c := b 0 ^ 6) (pow_ne_zero _ (hNonzero 0)) (n := m768693 D δ b 0 ^ 2 +
      b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) ?_ ?_
    · have := hNonzero 0
      unfold firstChartExpression
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := valuation_pow_le u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := valuation_mul_le u (valuation_mul_le u (valuation_mul_le u (hb1 1) (hb1 2))
          (hLabelBound 1 3)) (hLabelBound 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine valuation_le_one_of_mul_eq u (c := b 2 ^ 13) (pow_ne_zero _ (hNonzero 2)) (n := b 0 ^ 7 *
      m768693 D δ b 2 ^ 2 + derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 +
          octicDifference b * b 0 * derivativeBracket D b 1 3))
      ?_ ?_
    · have := hNonzero 2
      unfold secondChartExpression
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have h6 := valuation_pow_le u (hmi 2) 2
        rw [← pow_mul] at h6
        have := valuation_mul_le u (valuation_pow_le u (hb 0) 7) h6
        rwa [← pow_add] at this
      · have hA := valuation_mul_le u (valuation_mul_le u (valuation_pow_le u (hb 2) 8) (hb1 3))
          (hLabelBound 0 1)
        have hB := valuation_mul_le u (valuation_mul_le u hbe (hb1 0)) (hLabelBound 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := valuation_mul_le u (hLabelBound 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : octicDifference b = 0
    · unfold weightedSymbol
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have hPow20 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← imported_bound_spec 1]
      exact (Valuation.ne_zero_iff u).mpr (hNonzero 1)
    have hLamBound : u (lam D b) ≤ 1 := by
      refine valuation_le_one_of_mul_eq u (c := b 1 * b 3) (mul_ne_zero (hNonzero 1) (hNonzero 3)) (n := derivativeBracket D b 3 1)
        ?_ ?_
      · have := hNonzero 1
        have := hNonzero 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, imported_bound_spec 1, imported_bound_spec 3, ← pow_two]
        exact hLabelBound 3 1
    have hg : u (octicDifference b / b 3 ^ 8) ≤ 1 := by
      refine valuation_le_one_of_mul_eq u (c := b 3 ^ 8) (pow_ne_zero _ (hNonzero 3)) (n := octicDifference b) ?_ ?_
      · have := hNonzero 3
        field_simp
      · rw [Valuation.map_pow, imported_bound_spec 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, imported_bound_spec 1, imported_bound_spec 3, div_self hμ]
    have hN : u (δ (octicDifference b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (octicDifference b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine valuation_le_one_of_mul_eq u (c := 2 * b 1 ^ 5) (mul_ne_zero hPow20 (pow_ne_zero _ (hNonzero 1)))
      (n := lam D b * (δ (octicDifference b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (octicDifference b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := hNonzero 1
      have := hNonzero 3
      unfold weightedSymbol symbol
      generalize δ (octicDifference b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (octicDifference b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, imported_bound_spec 1, imported_bound_spec 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' hLamBound hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem mk_pow4 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, one_eq_mk_zero_zero3]; simp
  | succ k ih =>
    rw [pow_succ, ih, mk_mul_mk2]
    push_cast
    congr 1 <;> ring

theorem eq_one_of_pow_eight_eq_one2 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero2 hx
  rw [mk_pow4, one_eq_mk_zero_zero3] at h
  have h1 := congrArg size2 h
  have h2 := congrArg secondaryOrder h
  simp only [dim_mk, valuation_order_mk] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, one_eq_mk_zero_zero3]

theorem valuation_eq_one_of_pow_eight_neg_one {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply eq_one_of_pow_eight_eq_one2
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem valuation_of_unit_scaled_perm {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem coord_sup_eq_of_valuation_perm {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (hWitness : ∀ j, v (b j) = v (a (σ j))) : n746359 v b = n746359 v a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [hWitness]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [hWitness] using this

theorem generator_div_and_mul_mem_box {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ comparisonList D δ a ζ)
    (hy : y ∈ comparisonList D δ a ζ) : x / y ∈ pairing_radical_bound D δ a ζ ∧ x * y ∈ pairing_radical_bound D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := bounded_products_closure (comparisonList D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem valuation_div_le_one_iff2 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem finite_place_transformed_tuple_facts {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ n746359 w b = n746359 w a ∧
    n746359 u b = n746359 u a ∧ n746359 u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = n746359 u a) ∧ u 2 = 1 ∧ secondaryOrder (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with hZetaDef2
  have hZetaPowEight : ζ ^ 8 = -1 := by rw [hZetaDef2, ← map_pow, h.quadrilateralBound_spec, map_neg, map_one]
  obtain ⟨-, -, -, hRewrite2, hPEq11⟩ := transformed_tuple_properties a ζ
  obtain ⟨σ, e, he⟩ := hRewrite2 b hb
  have hZeta : ζ ≠ 0 := by
    intro h0
    rw [h0] at hZetaPowEight
    norm_num at hZetaPowEight
  have hw := valuation_of_unit_scaled_perm w (valuation_eq_one_of_pow_eight_neg_one w hZetaPowEight) he
  have hu := valuation_of_unit_scaled_perm u (valuation_eq_one_of_pow_eight_neg_one u hZetaPowEight) he
  obtain ⟨h2g, haAux, -, -⟩ := cone_generators_membership D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have hBase4 : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have hNonzero : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [eq_mk_dim_neg_valuation_order3 hNonzero, h.place.1, h.place.2 c, neg_zero, one_eq_mk_zero_zero3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ hZeta) (h.presentedSubmodule.ne _)
  · exact hPEq11 hZetaPowEight h.presentedSubmodule.eq b hb
  · exact coord_sup_eq_of_valuation_perm w σ hw
  · exact coord_sup_eq_of_valuation_perm u σ hu
  · intro h0
    have hle : u (a 0) ≤ n746359 u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.presentedSubmodule.ne 0 hle
  · intro j j' hJ3
    rw [hw, hw] at hJ3
    rw [hu, hu]
    have hNonzero := h.presentedSubmodule.ne (σ j')
    have hmem := (generator_div_and_mul_mem_box D δ a ζ (haAux (σ j)) (haAux (σ j'))).1
    have hs := (h.hOrderAgree _ hmem).2 ((valuation_div_le_one_iff2 w hNonzero).mpr hJ3)
    exact (valuation_div_le_one_iff2 u hNonzero).mp hs
  · intro j j' hJ3
    rw [hu, hu]
    exact h.isPlace u h.place (σ j) (σ j') (σ.injective.ne hJ3)
  · have := hBase4 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ pairing_radical_bound D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (generator_div_and_mul_mem_box D δ a ζ h2g h2g).2
    rw [(h.hOrderAgree 4 hmem).1]
    have := hBase4 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, one_eq_mk_zero_zero3, valuation_order_mk, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem valuation_mapped_octic_root {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have hMulLe33 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem deriv_const_pow_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem pow_mem_bounded_products {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ boundedLaurentProducts N L) : ∀ k : ℕ, g ^ k ∈ boundedLaurentProducts (k * N) L
  | 0 => by simpa using (bounded_products_closure L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (bounded_products_closure L).2.2.1 _ _ _ _ (pow_mem_bounded_products L N g hg k) hg

theorem order_transfer_of_mul_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : IsGeometricValuation K u)
    (hs : ∀ g ∈ T, secondaryOrder (w g) = secondaryOrder (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : OrderCompatibleAt w u (g * c) := by
  simp only [OrderCompatibleAt, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [secondaryOrder]
  · rw [(hs g hg).1]
    exact (le_one_iff_order_nonneg_of_dim_zero h0 (hP.1 g)).mp h1

theorem order_transfer_for_aux_expressions {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    (∀ j j', OrderCompatibleAt w u (b j / b j')) ∧ (∀ p q j, OrderCompatibleAt w u (derivativeBracket D b p q / b j ^ 2)) ∧
    (∀ j, OrderCompatibleAt w u (octicDifference b / b j ^ 8)) ∧ (∀ m j, OrderCompatibleAt w u (m768693 D δ b m / b j ^ 3)) ∧
    (∀ j, OrderCompatibleAt w u (firstChartExpression D δ b * b j)) ∧ (∀ j, OrderCompatibleAt w u (secondChartExpression D δ b * b j)) ∧
    (∀ j, OrderCompatibleAt w u (secondChartExpression D δ ![b 0, b 2, b 1, b 3] * b j)) ∧
        OrderCompatibleAt w u (weightedSymbol D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (transformed_tuple_properties a ζ).2.2.2.1 b hb
  have hC := cone_generators_membership D δ a ζ
  have hA := bounded_products_closure (comparisonList D δ a ζ)
  have g1 : ∀ x, x ∈ comparisonList D δ a ζ → x ∈ boundedLaurentProducts 1 (comparisonList D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ boundedLaurentProducts N (comparisonList D δ a ζ) → g ∈ pairing_radical_bound D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ pairing_radical_bound D δ a ζ → w c = 1 → u c = 1 → OrderCompatibleAt w u (g * c) :=
    fun g c hg hw hu => order_transfer_of_mul_unit w u _ h.place h.hOrderAgree hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => valuation_mapped_octic_root v h.quadrilateralBound_spec
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => deriv_const_pow_mul D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have scale2 := pow_mem_bounded_products (comparisonList D δ a ζ)
  have ga : ∀ j, a j ∈ boundedLaurentProducts 1 (comparisonList D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : derivativeBracket D b p q / b j ^ 2 =
        (derivativeBracket D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [derivativeBracket, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (scale2 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : octicDifference b / b j ^ 8 = (octicDifference b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (scale2 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : m768693 D δ b m / b j ^ 3 = (m768693 D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (scale2 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : firstChartExpression D δ b * b j = (firstChartExpression D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : secondChartExpression D δ b * b j = (secondChartExpression D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : secondChartExpression D δ ![b 0, b 2, b 1, b 3] * b j =
        (secondChartExpression D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (weightedSymbol D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem exists_common_max_coord {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    ∃ hK6, w (b hK6) = n746359 w b ∧ u (b hK6) = n746359 u a ∧ ∀ j, u (b j) ≤ n746359 u a := by
  obtain ⟨_, _, _, hu, _, hValEq, _⟩ := finite_place_transformed_tuple_facts D w u δ a z h b hb
  obtain ⟨hK6, -, hkReal⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ n746359 u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨hK6, hkReal.symm, le_antisymm (hle hK6) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b hK6)
  refine Finset.sup_le fun j _ => hValEq j hK6 ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) hkReal

theorem normalized_order_nonneg_of_bound {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (hK6 : Fin 4) (n : ℕ) (g : F) (hw : w (b hK6) = n746359 w b) (hu : u (b hK6) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : OrderCompatibleAt w u (g / b hK6 ^ n)) : 0 ≤ secondaryOrder (w g / n746359 w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem normalized_basic_orders {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    0 ≤ secondaryOrder (f670928 D w b) ∧ secondaryOrder (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧ 0 ≤ secondaryOrder (o153732 D w b) ∧
    0 ≤ secondaryOrder (o097893 w b) ∧ 0 ≤ secondaryOrder (normalizedFirstMinor D w b) := by
  obtain ⟨hNonzero, _, _, _, hμ, hValEq, hmax, _⟩ := finite_place_transformed_tuple_facts D w u δ a z h b hb
  obtain ⟨hwAux7, hLabelBound, hbe, _⟩ := order_transfer_for_aux_expressions D w u δ a z h b hb
  obtain ⟨hK6, hw, hu, hle⟩ := exists_common_max_coord D w u δ a z h b hb
  obtain ⟨hBoundD, -, hPowEight2⟩ := minor_det_and_octic_bounds D u δ b (n746359 u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ secondaryOrder (w (derivativeBracket D b p q) / n746359 w b ^ 2) := fun p q =>
    normalized_order_nonneg_of_bound w u b _ hK6 2 _ hw hu hμ (hBoundD p q) (hLabelBound p q hK6)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = n746359 u a := by
    rcases le_total (w (b 0)) (w (b 1)) with hPair2 | hAux2
    · refine ⟨1, (max_eq_right hPair2).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (hValEq 0 1 hPair2)] at this
    · refine ⟨0, (max_eq_left hAux2).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (hValEq 1 0 hAux2)] at this
  obtain ⟨j, hj, huNonzero2⟩ := hem
  have hRatioEq9 : e721402 w b = w (b j / b hK6) := by
    show max (w (b 0)) (w (b 1)) / n746359 w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, normalized_order_nonneg_of_bound w u b _ hK6 8 _ hw hu hμ hPowEight2 (hbe hK6), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
    show 0 ≤ secondaryOrder ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) / n746359 w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [hRatioEq9, (hwAux7 j hK6).1, Valuation.map_div, huNonzero2, hu, div_self hμ, one_eq_mk_zero_zero3, valuation_order_mk, neg_zero]
  · rw [hRatioEq9]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (hNonzero j) (hNonzero hK6))
  · show 0 ≤ secondaryOrder (max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) / n746359 w b ^ 2)
    rcases max_choice (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem exists_coord_eq_sup {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = n746359 w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem coord_max_of_mono {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (hInvJNonneg : Fin 4)
    (hj0 : w (b hInvJNonneg) = n746359 w b) : u (b hInvJNonneg) = n746359 u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ hInvJNonneg)
  · refine Finset.sup_le fun j _ => hmono j hInvJNonneg ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem coord_one_max_of_zero_two_not_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hPEq11 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ n746359 w b)
    (h2 : w (b 2) ≠ n746359 w b) : w (b 1) = n746359 w b := by
  have hle : ∀ j, w (b j) ≤ n746359 w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨hInvJNonneg, hj0⟩ := exists_coord_eq_sup w b
  have h3 : w (b 3) = n746359 w b := by
    fin_cases hInvJNonneg
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have relativeMass : w (b 0) < n746359 w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < n746359 w b := lt_of_le_of_ne (hle 1) h1
  have routing_lower_bound : w (b 2) < n746359 w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = n746359 w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ relativeMass zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < n746359 w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ routing_lower_bound zero_le (by norm_num)
  rw [hPEq11] at e1
  exact absurd e1 (ne_of_lt e2)

theorem aux_minor_and_selected_orders_nonneg {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    (∀ k, 0 ≤ secondaryOrder (normalizedCubicMinor D w δ b k)) ∧ 0 ≤ secondaryOrder (chartBound5 D w δ b) := by
  obtain ⟨hNonzero, hPEq11, -, hUnit, hBoundC2, hmono, -, hu2, -, -⟩ := finite_place_transformed_tuple_facts D w u δ a z h b hb
  obtain ⟨-, -, -, hOrderA, hG0, hGEstimate3, hOrderB, -⟩ := order_transfer_for_aux_expressions D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ n746359 u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := aux_bounds_at_max_coords D u δ b (n746359 u b) h.reg h.del hu2 hbu hNonzero
  constructor
  · intro k
    obtain ⟨hInvJNonneg, hj0⟩ := exists_coord_eq_sup w b
    have hTransfer40 := coord_max_of_mono w u b hmono hInvJNonneg hj0
    have hD := (minor_det_and_octic_bounds D u δ b (n746359 u b) h.reg h.del hbu).2.1 k
    have huFourth : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (m768693 D δ b k / b hInvJNonneg ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, hTransfer40, m768693, map_mul, huFourth, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (hOrderA k hInvJNonneg).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold chartBound5
    split_ifs with hA hB
    · have hk := (hG0 0).2 (hE.1 (coord_max_of_mono w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (hGEstimate3 2).2 (hE.2.1 (coord_max_of_mono w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := coord_one_max_of_zero_two_not_max w b hPEq11 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ n746359 u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [hNonzero]
      have hEPrime := aux_bounds_at_max_coords D u δ ![b 0, b 2, b 1, b 3] (n746359 u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = n746359 u b := coord_max_of_mono w u b hmono 1 hw1
      have hle : u (secondChartExpression D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := hEPrime.2.1 hu1
      have hk := (hOrderB 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem coord_sup_eq_pair_max {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem valuation_eq_of_octic_diff_lt {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with hlt | hlt
  · have hMulLe33 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have hMulLe33 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem symbol_order_nonneg_of_octic_gap {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : BoxIntegralityHypotheses D w u δ a z) (b : Fin 4 → F) (hb : AdmissibleTransformation a (algebraMap K F z) b) :
    IsAdmissibleBlock D w δ b → o097893 w b < e721402 w b ^ 8 → 0 ≤ secondaryOrder (w (weightedSymbol D δ b)) := by
  intro hR hnb
  obtain ⟨hNonzero, hPEq11, -, -, -, hmono, hmax, hu2, -, -⟩ := finite_place_transformed_tuple_facts D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  have hN : n746359 w b ≠ 0 := by
    have hle : w (b 0) ≤ n746359 w b := by
      rw [coord_sup_eq_pair_max]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have hNBound : 0 < n746359 w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (octicDifference b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right hNBound).mp hnb
  have hPair2 : w (b 0) = w (b 1) := valuation_eq_of_octic_diff_lt w _ _ hbe
  have hMax23Eq : max (w (b 2)) (w (b 3)) = n746359 w b := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), coord_sup_eq_pair_max] at hem
      rw [coord_sup_eq_pair_max]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have hMaxSwap : n746359 w (swapPairs3 b) = n746359 w b := by
        rw [coord_sup_eq_pair_max, coord_sup_eq_pair_max]
        simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold e721402 at hA
      rw [hMaxSwap, div_eq_one_iff_eq hN] at hA
      simpa only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply valuation_eq_of_octic_diff_lt w
    have hBNe5 : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination hPEq11
    rw [← hBNe5, hMax23Eq]
    have hM : max (w (b 0)) (w (b 1)) ≤ n746359 w b := by rw [coord_sup_eq_pair_max]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have hB0EqB1 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 hPair2.le) (hmono 1 0 hPair2.ge)
  have hB2EqB3 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have hEntry01 := hmax 0 1 (by decide)
  have hPP23Eq := hmax 2 3 (by decide)
  rw [← hB0EqB1, max_self] at hEntry01
  rw [← hB2EqB3, max_self] at hPP23Eq
  have imported_bound_spec : ∀ j, u (b j) = n746359 u a := by
    intro j
    fin_cases j
    exacts [hEntry01, hB0EqB1 ▸ hEntry01, hPP23Eq, hB2EqB3 ▸ hPP23Eq]
  have hE := (aux_bounds_at_max_coords D u δ b (n746359 u a) h.reg h.del hu2 (fun j =>
      (imported_bound_spec j).le) hNonzero).2.2 imported_bound_spec
  exact (order_transfer_for_aux_expressions D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem valuation_order_zero8 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

theorem valuation_order_one8 : secondaryOrder (1 : Γ) = 0 := by rw [one_eq_mk_zero_zero3, valuation_order_mk, neg_zero]

theorem valuation_order_mul9 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y :=
  (dim_and_order_mul3 hx hy).2

theorem valuation_order_inv11 (x : Γ) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, valuation_order_zero8, neg_zero]
  have h1 := valuation_order_mul9 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valuation_order_one8] at h1
  omega

theorem valuation_order_pow6 (x : Γ) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, valuation_order_one8, valuation_order_zero8, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), valuation_order_zero8, mul_zero]
  induction n with
  | zero => rw [pow_zero, valuation_order_one8]; simp
  | succ n ih =>
    rw [pow_succ, valuation_order_mul9 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem order_mul_nonneg {x y : Γ} (hx : 0 ≤ secondaryOrder x) (hy : 0 ≤ secondaryOrder y) : 0 ≤ secondaryOrder (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, valuation_order_zero8]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, valuation_order_zero8]
  rw [valuation_order_mul9 h0 h1]
  omega

theorem order_pow_nonneg {x : Γ} (hx : 0 ≤ secondaryOrder x) (n : ℕ) : 0 ≤ secondaryOrder (x ^ n) := by
  rw [valuation_order_pow6]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem order_max_nonneg {x y : Γ} (hx : 0 ≤ secondaryOrder x) (hy : 0 ≤ secondaryOrder y) : 0 ≤ secondaryOrder (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem order_finset_sup_nonneg2 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ secondaryOrder (f i)) :
    0 ≤ secondaryOrder (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ secondaryOrder x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ secondaryOrder ⊥
    rw [hb, valuation_order_zero8]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem order_octic_max_quotient_nonneg {e n m f : Γ} (he : 0 ≤ secondaryOrder e) (hn : 0 ≤ secondaryOrder n) (hm : secondaryOrder m = 0)
    (hm0 : m ≠ 0) (hf : secondaryOrder f = 0) (hfNeZero2 : f ≠ 0) :
    0 ≤ secondaryOrder (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, valuation_order_zero8]
  by_cases hnNonneg : n = 0
  · rw [hnNonneg, zero_pow (by norm_num), mul_zero, zero_div, valuation_order_zero8]
  have hc : secondaryOrder (f * m ^ 8) = 0 := by
    rw [valuation_order_mul9 hfNeZero2 (pow_ne_zero _ hm0), valuation_order_pow6, hf, hm]
    simp
  have hMBound : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hnNonneg) (le_max_left _ _))
  have hM : secondaryOrder (max n (f * m ^ 8)) = secondaryOrder n ∨ secondaryOrder (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, valuation_order_mul9 (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ hnNonneg))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) hMBound)), valuation_order_inv11,
    valuation_order_mul9 (pow_ne_zero _ he0) (pow_ne_zero _ hnNonneg),
    valuation_order_mul9 (pow_ne_zero _ hm0) hMBound, valuation_order_pow6, valuation_order_pow6,
    valuation_order_pow6, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem global_orders_nonneg_of_tuple_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : secondaryOrder (w 4) = 0) (hFour2 : w 4 ≠ 0)
    (hc : ∀ b, AdmissibleTransformation a ζ b → 0 ≤ secondaryOrder (f670928 D w b) ∧ secondaryOrder (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧
      0 ≤ secondaryOrder (o153732 D w b) ∧ 0 ≤ secondaryOrder (o097893 w b) ∧
          0 ≤ secondaryOrder (normalizedFirstMinor D w b) ∧ (∀ k, 0 ≤ secondaryOrder (normalizedCubicMinor D w δ b k)) ∧
      0 ≤ secondaryOrder (chartBound5 D w δ b) ∧ (IsAdmissibleBlock D w δ b → o097893 w b < e721402 w b ^ 8 →
          0 ≤ secondaryOrder (w (weightedSymbol D δ b)))) :
    0 ≤ secondaryOrder (selectedPrimaryBoundSquared D w δ a ζ) ∧ 0 ≤ secondaryOrder (selectedSecondaryBound D w δ a ζ) := by
  have hB := transformed_tuple_properties a ζ
  have hz2 : ∀ b, AdmissibleTransformation a ζ b → IsAdmissibleBlock D w δ b → 0 ≤ secondaryOrder (primaryBoundSquared D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, hPowNe2, hnn, hnb, -, -, -, hSymbolBound⟩ := hc b hb
    unfold primaryBoundSquared
    refine order_max_nonneg (order_max_nonneg (order_pow_nonneg (order_mul_nonneg hnn hep) 2) ?_) ?_
    · unfold p531163
      exact order_octic_max_quotient_nonneg hep hnb hem hPowNe2 h4 hFour2
    · split_ifs with hlt
      · exact order_pow_nonneg (hSymbolBound hR hlt) 2
      · rw [valuation_order_zero8]
  have hKleinLe : ∀ b, AdmissibleTransformation a ζ b → 0 ≤ secondaryOrder (chartBoundSup D w δ b) := by
    intro b hb
    unfold chartBoundSup
    exact order_finset_sup_nonneg2 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨hFDef5, -, -, -, -, -, hCAux17, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold selectedPrimaryBoundSquared
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact order_pow_nonneg (order_max_nonneg (order_mul_nonneg hpn hFDef5)
        (order_pow_nonneg (hmn 2) 2)) 2
    · exact order_pow_nonneg (order_max_nonneg hFDef5 (order_finset_sup_nonneg2 _ _ hCAux17)) 4
  · unfold selectedSecondaryBound
    split_ifs with h1 h2
    · unfold secondaryBound
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact order_mul_nonneg hnn hep
      · exact hKleinLe _ (hB.2.1 _)
    · exact hKleinLe _ (hB.2.1 _)
    · exact hKleinLe _ hB.1

end box_integrality

theorem box_integrality : BoxIntegrality := by
  intro K F _ _ _ _ _ D S a z X hz hSolution hAvoid d n hn hEndpoint
  obtain ⟨u, hlg, hcst, hD, hDerivAux4, hSumBound4⟩ := hEndpoint
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases hKey : D g = 0
    · rw [hKey, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => hKey (by rw [h0, map_zero])
    have hHom2 : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have hUD : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr hKey
    rw [box_integrality.le_one_iff_order_nonneg_of_dim_zero hHom2 (hlg g)] at hg
    rw [box_integrality.le_one_iff_order_nonneg_of_dim_zero hUD (hlg _)]
    exact le_trans hn ((hD g hKey).1 hg)
  have hS : box_integrality.BoxIntegralityHypotheses D (S.w d) u (S.δ d) a z :=
    ⟨hz, hSolution, hAvoid, ⟨hlg, hcst⟩, reg, hDerivAux4, hSumBound4⟩
  have hB := box_integrality.transformed_tuple_properties a (algebraMap K F z)
  have hc : ∀ b, box_integrality.AdmissibleTransformation a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := box_integrality.normalized_basic_orders D (S.w d) u (S.δ d) a z hS b hb
    let h2 := box_integrality.aux_minor_and_selected_orders_nonneg D (S.w d) u (S.δ d) a z hS b hb
    let h3 := box_integrality.symbol_order_nonneg_of_octic_gap D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := box_integrality.finite_place_transformed_tuple_facts D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := box_integrality.global_orders_nonneg_of_tuple_bounds D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (box_integrality.normalized_basic_orders D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := box_integrality.normalized_basic_orders D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
