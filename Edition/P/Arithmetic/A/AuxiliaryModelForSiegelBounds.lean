/- Reading edition
Constructs auxiliary model data for the Siegel height argument from polynomial support and
a generating pair satisfying the stated degree and height hypotheses.
-/

import P.Arithmetic.I.IntegralPointReductionStatements
import P.Arithmetic.B.BoundedShearedPlaneModelConstruction
import P.NumberFields.C.CommonDenominatorWithHeightBounds
import P.NumberFields.C.CurveInputHeightNonnegativity
import P.Arithmetic.C.CoefficientHouseSumsAndSubstitutions

namespace ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
open NumberField NumberFields MvPolynomial

theorem exists_siegel_model_of_generators : boundedShearedPlaneModel := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := exists_bounded_common_denominator5 K _ G.support fun toExponent2 => G.coeff toExponent2
  have hHNonneg : 0 ≤ H := (D.TranscendenceBasisAlgSize.height_nonneg4 _).trans (hH 0)
  have hf : 1 ≤ fieldConstant2 K := one_le_field_constant2
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ toExponent2 ∈ G.support, StatementData.ht (G.coeff toExponent2) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun toExponent2 _ => hH toExponent2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        EffectiveDiophantineBounds.boundedShearedPlaneModel.bivariate_support_card_le2 G hδ) hHNonneg
  have hSelection : ∀ toExponent2, (∑ n ∈ G.support, monomial n (z n)).coeff toExponent2 = if toExponent2 ∈
      G.support then z toExponent2 else 0 := fun toExponent2 => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine EffectiveDiophantineBounds.boundedShearedPlaneModel.normalize_with_positions δ K i G Ω x y 1 le_rfl (H +
      fieldConstant2 K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun toExponent2 => ?_) (fun toExponent2 => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, hSelection]
    split_ifs with h
    · exact (hz toExponent2 h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [hSelection, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) hHNonneg
    split_ifs with h
    · exact (hz toExponent2 h).2.trans (by linarith)
    · simp only [map_zero, D.TranscendenceBasisAlgSize.house_zero2, zero_le_one, max_eq_left, Real.log_one]
      linarith

end ArithmeticCore.EffectiveDiophantineBounds.SourceBounds
