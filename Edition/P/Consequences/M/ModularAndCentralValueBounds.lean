/- Reading edition
Combines modular degree, cusp form and analytic growth estimates to establish conditional
generator height and central value numerator bounds alongside related modular estimates.
-/

module
public import P.Consequences.E.ExplicitModularTranslateCount
public import P.Consequences.E.ExplicitPeriodMultiplierConstant
public import P.Consequences.E.ExplicitWeightTwoCuspFormSize
public import P.Consequences.M.ModularFibreDegreeEstimate
public import P.Consequences.A.AbcBoundForInvariantTwelfthRoot
public import P.Consequences.A.AbcModularParametrizationAssembly
public import P.Consequences.C.CuspFormDerivativeBoundAtOne
public import P.Consequences.W.WeightTwoCuspFormMellinBounds
public import P.Consequences.E.ExplicitEntireFunctionDerivativeBound
public import P.Consequences.R.RegulatorAndRankBoundAssembly
public import P.Consequences.C.CentralLValueNumeratorEstimate

@[expose] public section

namespace ArithmeticResults

theorem modular_fibre_degree_bound : ModularFibreDegreeBound := modular_fibre_degree_bound2 period_multiplier_bound cusp_form_size_bound

theorem l_function_strip_growth_bound : LFunctionStripGrowthBound := mellin_strip_bound_of_level_estimate cusp_form_size_bound

theorem abc_modular_parametrization_bound : AbcModularParametrizationBound :=
    abc_modular_parametrization_bound2 modular_fibre_degree_bound abc_to_invariant_bound

theorem conditional_generator_height_bound : ConditionalGeneratorHeightBound :=
    rank_bound_assembly cusp_form_derivative_bound_at_one l_function_strip_growth_bound entire_iterated_deriv_one_bound

theorem central_value_numerator_bound : CentralValueNumeratorBound :=
  central_value_numerator_bound2 cusp_form_derivative_bound_at_one l_function_strip_growth_bound entire_iterated_deriv_one_bound

theorem modular_and_central_value_bounds :
    ModularTranslateCountBound ∧ PeriodMultiplierBound ∧ CuspFormSizeBound ∧ ModularFibreDegreeBound ∧
        AbcToInvariantBound ∧ AbcModularParametrizationBound ∧ FrickeCentralDerivativeBound ∧
      LFunctionStripGrowthBound ∧ ZeroFreeCentralDerivativeBound ∧ ConditionalGeneratorHeightBound ∧ CentralValueNumeratorBound :=
  ⟨modular_translate_count_bound, period_multiplier_bound, cusp_form_size_bound, modular_fibre_degree_bound, abc_to_invariant_bound,
    abc_modular_parametrization_bound, cusp_form_derivative_bound_at_one, l_function_strip_growth_bound,
        entire_iterated_deriv_one_bound, conditional_generator_height_bound,
    central_value_numerator_bound⟩

end ArithmeticResults
