/- Reading edition
Chooses among y, 1 − y and y⁻¹ to express the local contribution as the difference of
normalized orders of a coordinate and its derivative.
-/

module
public import P.Arithmetic.L.LocalAndGlobalDeterminantHypotheses

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open ArithmeticCore.UniformSelection.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem normalized_ord_eq_neg_log_div (w : pairConsistencyIndicator L) (q : ℕ) (y : L) :
    normalizedValue2 w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (ord2 w (q : L) : ℝ) := by
  simp [normalizedValue2, ord2]

private theorem ord_prime_cast_pos_of_over {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < ord2 w (q : L) := by
  have hqPos2 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr hqPos2
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < ord2 w (q : L) := by
    unfold ord2
    omega
  exact_mod_cast this

private theorem normalized_ord_eq_zero_of_valuation_eq_one3 (w : pairConsistencyIndicator L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    normalizedValue2 w q y = 0 := by
  rw [normalized_ord_eq_neg_log_div, h, WithZero.log_one]
  simp

private theorem normalized_ord_pos_of_valuation_lt_one {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < normalizedValue2 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [normalized_ord_eq_neg_log_div]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (ord_prime_cast_pos_of_over hw)

private theorem normalized_ord_neg_of_valuation_gt_one {w : pairConsistencyIndicator L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : normalizedValue2 w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [normalized_ord_eq_neg_log_div]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (ord_prime_cast_pos_of_over hw)

private theorem normalized_ord_inv (w : pairConsistencyIndicator L) (q : ℕ) (y : L) : normalizedValue2 w q y⁻¹ = -normalizedValue2 w q y := by
  rw [normalized_ord_eq_neg_log_div, normalized_ord_eq_neg_log_div, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem normalized_ord_neg_inv_square (w : pairConsistencyIndicator L) (q : ℕ) (y : L) : normalizedValue2 w q (-(y ^ 2)⁻¹) = -2 * normalizedValue2 w q y := by
  rw [normalized_ord_eq_neg_log_div, normalized_ord_eq_neg_log_div, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem local_coordinate_choice : LocalCoordinateChoice := by
  intro L _ _ w q y hy0 hy1 hw
  have hNonnegAux3 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have hOne5 : normalizedValue2 w q 1 = 0 := normalized_ord_eq_zero_of_valuation_eq_one3 w q (map_one _)
  have hNegOne6 : normalizedValue2 w q (-1) = 0 := normalized_ord_eq_zero_of_valuation_eq_one3 w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := normalized_ord_pos_of_valuation_lt_one hw hy0 h
    have h1 := normalized_ord_eq_zero_of_valuation_eq_one3 w q hv1
    refine ⟨0, by simpa [coordinateTransform2] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [localContribution, coordinateTransform2, coordinateDerivative, Matrix.cons_val_zero, h1, hOne5]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := normalized_ord_eq_zero_of_valuation_eq_one3 w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := normalized_ord_pos_of_valuation_lt_one hw hNonnegAux3 h'
      refine ⟨1, by simpa [coordinateTransform2] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [localContribution, coordinateTransform2, coordinateDerivative, Matrix.cons_val_one, Matrix.cons_val_zero, h0, hNegOne6]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := normalized_ord_eq_zero_of_valuation_eq_one3 w q h'
      refine ⟨0, by simpa [coordinateTransform2] using h.le, ?_, fun _ => by simpa [coordinateTransform2] using h0⟩
      simp only [localContribution, coordinateTransform2, coordinateDerivative, Matrix.cons_val_zero, h0, h1, hOne5]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := normalized_ord_neg_of_valuation_gt_one hw h
    have hNegReal := normalized_ord_neg_of_valuation_gt_one hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change localContribution (normalizedValue2 w q) y = normalizedValue2 w q y⁻¹ - normalizedValue2 w q (-(y ^ 2)⁻¹)
      rw [normalized_ord_inv, normalized_ord_neg_inv_square, localContribution]
      have hWitness := normalized_ord_eq_neg_log_div w q (1 - y)
      rw [hv1, ← normalized_ord_eq_neg_log_div] at hWitness
      rw [hWitness]
      simp only [max_def]
      split_ifs <;> linarith

end ArithmeticCore.UniformSelection.PolyNorms
