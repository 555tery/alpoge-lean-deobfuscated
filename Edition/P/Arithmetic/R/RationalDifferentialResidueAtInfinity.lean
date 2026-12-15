/- Reading edition
Shows that polynomial differentials have zero residue at poles of a separating parameter
and computes rational residues at simple poles using monic division remainders.
-/

module
public import P.AdditionalResults.R.ResiduesOfPowersInRationalField

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private lemma valuation_algebra_map_le_one4 (b : Place2 k F) (c : k) : b.1 (algebraMap k F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [b.2.2 c hc]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private lemma valuation_eq_exp_one_of_order_neg_one {b : Place2 k F} {t : F} (hb : b.ord2 t = -1) :
    b.1 t = WithZero.exp 1 := by
  have h0 : b.1 t ≠ 0 := by
    intro h
    simp [Place2.ord2, h] at hb
  unfold Place2.ord2 at hb
  rw [← WithZero.exp_log h0]
  congr 1
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private lemma valuation_aeval_le_exp_of_degree_le {b : Place2 k F} {t : F} (ht : b.1 t = WithZero.exp 1) (Q : k[X])
    {m : ℕ} (hQ : Q.natDegree ≤ m) : b.1 (aeval t Q) ≤ WithZero.exp (m : ℤ) := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  have hi' : i ≤ m := by
    have := Finset.mem_range.1 hi
    omega
  rw [Algebra.smul_def, map_mul, map_pow, ht, ← WithZero.exp_nsmul]
  calc b.1 (algebraMap k F (Q.coeff i)) * WithZero.exp (i • (1 : ℤ))
      ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
        mul_le_mul' (valuation_algebra_map_le_one4 b _) le_rfl
    _ ≤ WithZero.exp (m : ℤ) := by
        rw [one_mul, WithZero.exp_le_exp]
        simpa using hi'

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private lemma valuation_aeval_monic_eq_exp_nat_degree {b : Place2 k F} {t : F} (ht : b.1 t = WithZero.exp 1) {B : k[X]}
    (hB : B.Monic) : b.1 (aeval t B) = WithZero.exp (B.natDegree : ℤ) := by
  have hPowBound8 : b.1 (t ^ B.natDegree) = WithZero.exp (B.natDegree : ℤ) := by
    rw [map_pow, ht, ← WithZero.exp_nsmul]
    simp
  have hlt : b.1 (∑ i ∈ Finset.range B.natDegree, algebraMap k F (B.coeff i) * t ^ i) <
      b.1 (t ^ B.natDegree) := by
    rw [hPowBound8]
    refine Valuation.map_sum_lt _ (by simp) fun i hi => ?_
    rw [map_mul, map_pow, ht, ← WithZero.exp_nsmul]
    calc b.1 (algebraMap k F (B.coeff i)) * WithZero.exp (i • (1 : ℤ))
        ≤ 1 * WithZero.exp (i • (1 : ℤ)) :=
          mul_le_mul' (valuation_algebra_map_le_one4 b _) le_rfl
      _ < WithZero.exp (B.natDegree : ℤ) := by
          rw [one_mul, WithZero.exp_lt_exp]
          simpa using Finset.mem_range.1 hi
  conv_lhs => rw [hB.as_sum]
  simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C]
  rw [Valuation.map_add_eq_of_lt_left _ hlt, hPowBound8]

private lemma residue_aeval_eq_zero_of_pole {t : F} (ht : IsSeparatingElement k t) {b : Place2 k F} (hb : b.ord2 t < 0)
    (q : k[X]) : residueMap8 k t b (aeval t q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, residue_add6 ht, hp, hq, add_zero]
  | monomial n a =>
    rw [aeval_monomial, residue_algebraMap_mul ht, ← zpow_natCast, residue_zpow_of_neg_valuation ht _ _ hb]
    simp [show (n : ℤ) ≠ -1 by omega]

theorem residue_div_eq_neg_remainder_coeff {t : F} (ht : IsSeparatingElement k t) {b : Place2 k F} (hb : b.ord2 t = -1)
    (N : k[X]) {B : k[X]} (hB : B.Monic) :
    residueMap8 k t b (aeval t N / aeval t B) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  have hB0 : aeval t B ≠ 0 := fun h => ht.1 ⟨B, hB.ne_zero, h⟩
  have hvt := valuation_eq_exp_one_of_order_neg_one hb
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hvt
    exact WithZero.exp_ne_zero hvt.symm
  have hsplit : aeval t N / aeval t B = aeval t (N %ₘ B) / aeval t B + aeval t (N /ₘ B) := by
    conv_lhs => rw [← modByMonic_add_div N B]
    rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hB0]
  rw [hsplit, residue_add6 ht, residue_aeval_eq_zero_of_pole ht (by omega), add_zero]
  rcases Nat.eq_zero_or_pos B.natDegree with hn | hn
  · obtain rfl : B = 1 := (Polynomial.Monic.natDegree_eq_zero hB).1 hn
    have := residue_algebraMap_mul ht b 0 0
    simpa [modByMonic_one] using this
  · have hDegR : ∀ j, B.natDegree ≤ j → (N %ₘ B).coeff j = 0 := fun j hj =>
      coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt N hB).trans_le
        (by rw [degree_eq_natDegree hB.ne_zero]; exact_mod_cast hj))
    set c := (N %ₘ B).coeff (B.natDegree - 1) with hc
    have hDegBound2 : (X * (N %ₘ B) - C c * B).natDegree ≤ B.natDegree - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [coeff_sub, coeff_X_mul, coeff_C_mul]
      by_cases hm' : m + 1 = B.natDegree
      · rw [hm', hB.coeff_natDegree, mul_one, show m = B.natDegree - 1 by omega, sub_self]
      · rw [hDegR m (by omega), coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    have hAux : aeval t (N %ₘ B) / aeval t B = algebraMap k F c * t ^ (-1 : ℤ) +
        aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, zpow_neg, zpow_one]
      field_simp
      ring
    have hUpper : b.1 (aeval t (X * (N %ₘ B) - C c * B) / (t * aeval t B) * derivativeWrt k b.u t) ≤ 1 := by
      have h1 := valuation_aeval_le_exp_of_degree_le hvt _ hDegBound2
      have h2 := valuation_derivative_le b hTNeZero
      rw [hb] at h2
      rw [map_mul, map_div₀, map_mul, hvt, valuation_aeval_monic_eq_exp_nat_degree hvt hB, div_eq_mul_inv]
      calc _ ≤ WithZero.exp ((B.natDegree - 1 : ℕ) : ℤ) *
            (WithZero.exp 1 * WithZero.exp (B.natDegree : ℤ))⁻¹ * WithZero.exp (1 - -1) :=
            mul_le_mul' (mul_le_mul' h1 le_rfl) h2
        _ = 1 := by
            rw [← WithZero.exp_add, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_add,
              ← WithZero.exp_zero]
            congr 1
            push_cast [Nat.cast_sub hn]
            ring
    rw [hAux, residue_add6 ht, residue_algebraMap_mul ht, residue_zpow_of_neg_valuation ht _ _ (by omega),
      residue_eq_zero_of_valuation_le_one ht _ hUpper, hb]
    simp

end ArithmeticCore.FrobeniusProjectiveFiltration
