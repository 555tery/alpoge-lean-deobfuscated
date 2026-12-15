/- Reading edition
Packages the reductions into theorems deriving the shifted box and nondegenerate curve
count bounds, and their ε-power upgrades, from the integral point bound and the bridge
propositions.
-/

module
public import P.Arithmetic.C.CurveCountingReductionStatements

@[expose] public section

namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration

theorem shifted_box_bound_of_inputs (V : ℕ → ℕ) (bound : IntegralPointBound V) (shift_evalEval_formula : ShiftEvalFormula)
    (shift_preserves_degree_bound : ShiftPreservesDegreeBound) (hGTransfer : ShiftPreservesAbsIrreducible)
        (shift_preserves_genus : ShiftPreservesGenus)
    (bivariate_eval_compat_holds : BivariateEvalCompat) (total_degree_bound_holds : BivariateTotalDegreeBound)
        (pow_mem_sup_span_of_approx : BivariateQuotientDimLeOne)
    (hPairEstimate8 : PolynomialParameterConstant) (hPairAux14 : ShiftedBoxBoundReduction) : ShiftedBoxCurveCountBound V :=
  hPairAux14 V bound shift_evalEval_formula shift_preserves_degree_bound hGTransfer shift_preserves_genus
      bivariate_eval_compat_holds total_degree_bound_holds pow_mem_sup_span_of_approx hPairEstimate8

theorem shifted_box_epsilon_of_inputs (V : ℕ → ℕ) (bound : IntegralPointBound V) (shift_evalEval_formula : ShiftEvalFormula)
    (shift_preserves_degree_bound : ShiftPreservesDegreeBound) (hGTransfer : ShiftPreservesAbsIrreducible)
        (shift_preserves_genus : ShiftPreservesGenus)
    (bivariate_eval_compat_holds : BivariateEvalCompat) (total_degree_bound_holds : BivariateTotalDegreeBound)
        (pow_mem_sup_span_of_approx : BivariateQuotientDimLeOne)
    (hPairEstimate8 : PolynomialParameterConstant) (hPairAux14 : ShiftedBoxBoundReduction) (height_bound_specialization :
        ShiftedBoxEpsilonUpgrade) :
    ShiftedBoxEpsilonBound :=
  height_bound_specialization V (shifted_box_bound_of_inputs V bound shift_evalEval_formula shift_preserves_degree_bound
      hGTransfer shift_preserves_genus bivariate_eval_compat_holds
    total_degree_bound_holds pow_mem_sup_span_of_approx hPairEstimate8 hPairAux14)

theorem nondegenerate_bound_of_inputs (V : ℕ → ℕ) (bound : IntegralPointBound V) (bivariate_eval_compat_holds : BivariateEvalCompat)
    (total_degree_bound_holds : BivariateTotalDegreeBound) (pow_mem_sup_span_of_approx : BivariateQuotientDimLeOne)
        (hPairEstimate8 : NondegenerateNoPolynomialParam)
    (hProjectiveInput3 : NondegenerateBoundReduction) : NondegenerateCurveCountBound V :=
  hProjectiveInput3 V bound bivariate_eval_compat_holds total_degree_bound_holds pow_mem_sup_span_of_approx hPairEstimate8

theorem nondegenerate_epsilon_of_inputs (V : ℕ → ℕ) (bound : IntegralPointBound V) (bivariate_eval_compat_holds : BivariateEvalCompat)
    (total_degree_bound_holds : BivariateTotalDegreeBound) (pow_mem_sup_span_of_approx : BivariateQuotientDimLeOne)
        (hPairEstimate8 : NondegenerateNoPolynomialParam)
    (hProjectiveInput3 : NondegenerateBoundReduction) (height_bound_specialization : NondegenerateEpsilonUpgrade) :
        BinaryProjectiveTriple :=
  height_bound_specialization V (nondegenerate_bound_of_inputs V bound bivariate_eval_compat_holds
      total_degree_bound_holds pow_mem_sup_span_of_approx hPairEstimate8 hProjectiveInput3)

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
