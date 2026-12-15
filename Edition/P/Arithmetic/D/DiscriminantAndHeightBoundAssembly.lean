/- Reading edition
Uses nonnegativity of logarithmic heights and the absolute discriminant term to combine
two estimates into a bound with an explicit constant.
-/

import P.Arithmetic.H.HeightBoundReductionFramework

noncomputable section
namespace ArithmeticCore.D
open NumberField Polynomial

def combinedConst (cm countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cm a N d + countable_algebraicClosure_rat a N d * (cm a N d + 1)

section
variable {F : Type} [Field F] [NumberField F]

private theorem normalized_height_nonneg2 (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem polynomial_height_nonneg {σ : Type} (P : MvPolynomial σ F) : 0 ≤ multivariateCoeffHeightSum P :=
  Finset.sum_nonneg fun _ _ => normalized_height_nonneg2 _

private theorem form_height_nonneg3 (G : (BinaryPolynomial F)[X]) : 0 ≤ nestedCoeffHeightSum G :=
  Finset.sum_nonneg fun _ _ => polynomial_height_nonneg _

private theorem log_abs_discr_nonneg6 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

private theorem one_add_log_abs_discr_le_input_height (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F) :
    1 + Real.log |(discr F : ℝ)| ≤ curveComplexity G α β lam := by
  unfold curveComplexity
  linarith [form_height_nonneg3 G, normalized_height_nonneg2 α, normalized_height_nonneg2 β, polynomial_height_nonneg lam]

end

theorem combine_height_estimates {cm countable_algebraicClosure_rat : ℕ → ℕ → ℕ → ℕ} (hm : IntegralModelReductionStatement cm) (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat) :
    ReductionOrSmallHeightStatement (combinedConst cm countable_algebraicClosure_rat) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hLamSpec := one_add_log_abs_discr_le_input_height G α β lam
  have hL := log_abs_discr_nonneg6 F
  have hOneLeD : 1 ≤ d := by
    rw [← hd]
    exact Module.finrank_pos
  refine ⟨hOneLeD, by linarith, hLamSpec, ?_⟩
  have hCmNonneg : (0 : ℝ) ≤ cm a N d := Nat.cast_nonneg _
  have hFactorNonneg : (0 : ℝ) ≤ countable_algebraicClosure_rat a N d := Nat.cast_nonneg _
  have hc1 : ((combinedConst cm countable_algebraicClosure_rat a N d : ℕ) : ℝ) = cm a N d + countable_algebraicClosure_rat a N d * (cm a N d + 1) := by
    unfold combinedConst
    push_cast
    ring
  rcases hm a N d F hd G α β lam hD s t hst with hFirstCase |
    ⟨ParameterInputIndex, α₁, β₁, auxPoly4, s', t', hRootSpec8, hDegBound20, hCoeffLogHouse, hAlphaLog, hLogBound45, hClosed4, hPairZeroOne, h1t, hRoot5, hlo, affine_height_linear_forms_le_add_const, hw⟩
  · left
    rw [hc1]
    nlinarith [mul_nonneg (mul_nonneg hFactorNonneg (by linarith : (0 : ℝ) ≤ cm a N d + 1)) (by linarith : (0 : ℝ) ≤ curveComplexity G α β lam)]
  right
  generalize curveComplexity G α β lam = lambdaBound2 at *
  have hShiftedXNonneg : 0 ≤ lambdaBound2 := by linarith
  have hΛ : 0 ≤ (cm a N d : ℝ) * lambdaBound2 := mul_nonneg hCmNonneg hShiftedXNonneg
  obtain ⟨m0, z, hWitnessSpec, hm0, hz, hLo, hFix, hMZeroAux, hMZeroBound, hxz⟩ :=
    hq a N d F hd ParameterInputIndex s' t' _ hΛ hD.a1 hD.N2 hRootSpec8 hCoeffLogHouse hPairZeroOne h1t hRoot5 hw
  have hK : ((combinedConst cm countable_algebraicClosure_rat a N d : ℕ) : ℝ) * lambdaBound2 = cm a N d * lambdaBound2 + countable_algebraicClosure_rat a N d * (cm a N d + 1) * lambdaBound2 := by
    rw [hc1]
    ring
  have hQ : (countable_algebraicClosure_rat a N d : ℝ) * (1 + cm a N d * lambdaBound2 + Real.log |(discr F : ℝ)|) ≤ countable_algebraicClosure_rat a N d * (cm a N d + 1) * lambdaBound2 := by
    have h : 1 + cm a N d * lambdaBound2 + Real.log |(discr F : ℝ)| ≤ (cm a N d + 1) * lambdaBound2 := by linarith
    calc (countable_algebraicClosure_rat a N d : ℝ) * (1 + cm a N d * lambdaBound2 + Real.log |(discr F : ℝ)|) ≤ countable_algebraicClosure_rat a N d * ((cm a N d + 1) * lambdaBound2) :=
          mul_le_mul_of_nonneg_left h hFactorNonneg
      _ = countable_algebraicClosure_rat a N d * (cm a N d + 1) * lambdaBound2 := by ring
  have hScaledProductNonneg : 0 ≤ (countable_algebraicClosure_rat a N d : ℝ) * (cm a N d + 1) * lambdaBound2 := mul_nonneg (mul_nonneg hFactorNonneg (by linarith)) hShiftedXNonneg
  have hCmMulLe : (cm a N d : ℝ) * lambdaBound2 ≤ ((combinedConst cm countable_algebraicClosure_rat a N d : ℕ) : ℝ) * lambdaBound2 := by linarith
  have hScaledLogDiscrBound : (countable_algebraicClosure_rat a N d : ℝ) * (1 + cm a N d * lambdaBound2 + Real.log |(discr F : ℝ)|) ≤
      ((combinedConst cm countable_algebraicClosure_rat a N d : ℕ) : ℝ) * lambdaBound2 := by linarith
  have hDCastNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨ParameterInputIndex, α₁, β₁, auxPoly4, m0, z, hRootSpec8, hDegBound20, fun i m => (hCoeffLogHouse i m).trans hCmMulLe, hAlphaLog.trans hCmMulLe, hLogBound45.trans hCmMulLe,
    fun m => (hClosed4 m).trans hCmMulLe, hm0.trans hScaledLogDiscrBound, fun i => ⟨(hWitnessSpec i).1, fun m => ((hWitnessSpec i).2.1 m).trans hScaledLogDiscrBound, (hWitnessSpec i).2.2⟩,
    fun l => ?_, ?_, ?_, hMZeroAux, hMZeroBound, hPairZeroOne, hxz⟩
  · have hwt : 0 ≤ wt a l := by fin_cases l <;> simp [wt]
    refine (hz l).trans (mul_le_mul_of_nonneg_left ?_ hwt)
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hDCastNonneg) hLo
    linarith
  · refine hFix.trans (mul_le_mul_of_nonneg_left ?_ hDCastNonneg)
    linarith

end ArithmeticCore.D
