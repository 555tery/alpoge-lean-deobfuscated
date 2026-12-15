/- Reading edition
Establishes closure of controlled approximation under multiplication, inversion, and
suitable sums, and uses equal term valuations to prove membership for nonzero polynomial
roots.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem valuation_add_lt_one2 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem valuation_sub_lt_one3 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem valuation_mul_lt_one_of_le_one {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem ne_zero_of_mem_H (𝒲 : ValuationCharData O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem log_deriv_error_mul_congruence (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := ne_zero_of_mem_H 𝒲 hy
  have hZero10 := ne_zero_of_mem_H 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem controlledApprox_mul (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.ControlledApprox D y)
    (hy' : 𝒲.ControlledApprox D y') : 𝒲.ControlledApprox D (y * y') := by
  unfold ValuationCharData.ControlledApprox at *
  rcases hy with rfl | ⟨hRootMem11, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨hDerivMem13, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y hRootMem11 y' hDerivMem13).1, ?_⟩
  have h := valuation_add_lt_one2 (valuation_add_lt_one2 (log_deriv_error_mul_congruence 𝒲 D hRootMem11 hDerivMem13) hy) hy'
  convert h using 2
  ring

private theorem controlled_approx_inv (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.ControlledApprox D y) :
    𝒲.ControlledApprox D y⁻¹ := by
  unfold ValuationCharData.ControlledApprox at *
  rcases hy with rfl | ⟨hRootMem11, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y hRootMem11
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := log_deriv_error_mul_congruence 𝒲 D hRootMem11 hinv
  rw [mul_inv_cancel₀ (ne_zero_of_mem_H 𝒲 hRootMem11), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have hBase4 : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert valuation_sub_lt_one3 (valuation_sub_lt_one3 hn hy) hBase4 using 2
  ring

omit [CharZero Ω] in
private theorem scaled_character_difference_lt_one (𝒲 : ValuationCharData O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine valuation_mul_lt_one_of_le_one ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have hAtomCount2 : s * (z / s) = z := by field_simp [ne_zero_of_mem_H 𝒲 hs]
    rw [hAtomCount2] at hm
    refine valuation_mul_lt_one_of_le_one h.le ?_
    convert valuation_add_lt_one2 hm hch using 2
    ring

private theorem controlledApprox_add (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.ControlledApprox D y)
    (hy' : 𝒲.ControlledApprox D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.ControlledApprox D (y + y') := by
  unfold ValuationCharData.ControlledApprox at *
  rcases hy with rfl | ⟨hRootMem11, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨hDerivMem13, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨hRootMem11, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := ne_zero_of_mem_H 𝒲 hRootMem11
  have hZero10 := ne_zero_of_mem_H 𝒲 hDerivMem13
  have hs0 := ne_zero_of_mem_H 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := valuation_mul_lt_one_of_le_one ht hy
  have e2 := valuation_mul_lt_one_of_le_one ht' hy'
  have hFirstProduct := scaled_character_difference_lt_one 𝒲 hRootMem11 hs ht
  have hSecondProduct := scaled_character_difference_lt_one 𝒲 hDerivMem13 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact valuation_add_lt_one2 (valuation_add_lt_one2 e1 e2) (valuation_add_lt_one2 hFirstProduct hSecondProduct)

private theorem log_deriv_error_pow_congruence (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := log_deriv_error_mul_congruence 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert valuation_add_lt_one2 hd he using 2
    push_cast
    ring

private theorem controlledApprox_of_pow (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (hApproxPow : 𝒲.ControlledApprox D (y ^ j)) : 𝒲.ControlledApprox D y := by
  unfold ValuationCharData.ControlledApprox at *
  rcases hApproxPow with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have hRootMem11 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨hRootMem11, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (log_deriv_error_pow_congruence 𝒲 D hRootMem11 k).2
  have hWitness : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert valuation_sub_lt_one3 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at hWitness

private theorem deriv_sub_scaled_error_lt_one (𝒲 : ValuationCharData O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (hMem127 : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := ne_zero_of_mem_H 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact valuation_mul_lt_one_of_le_one hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hMem127) hu
    rw [mul_comm]
    exact valuation_mul_lt_one_of_le_one ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem exists_equal_term_valuations_at_root {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (hEvalZero63 : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra hNonzero
  push Not at hNonzero
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hNonzero k₀ hk₀ k hk h).symm
    · exact hNonzero k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← hEvalZero63,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hRest := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hRest
  exact lt_irrefl _ hRest

omit [CharZero Ω] in
private theorem mem_H_of_equal_term_valuations (𝒲 : ValuationCharData O n) {y ci coeffJ : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : coeffJ ∈ 𝒲.H) (hji : j < i) (hLeN2 : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (coeffJ * y ^ j)) : y ∈ 𝒲.H := by
  have hcNonzeroAux := ne_zero_of_mem_H 𝒲 hj
  have hCoeffNeZero2 := ne_zero_of_mem_H 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / coeffJ) = 1 := by
    have hNonzero : O.valuation (coeffJ * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hcNonzeroAux (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / coeffJ * (coeffJ * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ hNonzero (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have hPowBound8 : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / coeffJ * (coeffJ * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans hLeN2) hPowBound8

omit [CharZero Ω] in
private theorem eq_zero_or_mem_of_root (𝒲 : ValuationCharData O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (hIndexWeightEq : g.natDegree ≤ n) (hCoeffMem44 : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (hEvalZero63 : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := exists_equal_term_valuations_at_root (O := O) hg hy hEvalZero63
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (hCoeffMem44 k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact mem_H_of_equal_term_valuations 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans hIndexWeightEq) heq

theorem controlled_approx_closure_laws : ControlledApproxClosureStatement := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨controlledApprox_mul 𝒲 D hy hy', controlled_approx_inv 𝒲 D hy,
      fun hs hle => controlledApprox_add 𝒲 D hy hy' hs hle⟩,
    controlledApprox_of_pow 𝒲 D, deriv_sub_scaled_error_lt_one 𝒲 D, eq_zero_or_mem_of_root 𝒲⟩

end ArithmeticCore.V.AtlasAssembly
