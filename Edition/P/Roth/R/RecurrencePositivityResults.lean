/- Reading edition
Assembles class forms, their degree count and sign control. Supplies global and eventual
nonnegativity tests for the stated class conditions and for valid recurrence lists of
order at most five.
-/

import P.Roth.M.MainClassificationFromInputs
import P.Roth.E.EffectiveSignThreshold
import P.Roth.O.OscillatingNegativityWindows
import P.Roth.M.MultiplicitySixEffectiveNegativity
import P.Roth.C.CriticalClassParameterBounds
import P.Roth.E.EffectiveStableThreshold
import P.Roth.E.EffectiveAlgebraicDataBound

namespace ArithmeticCore.Roth2.Positivity2

theorem class_forms_and_positivity :
    ClassFormExists2 ∧ ClassMultiplicityBound ∧ ComputableSignAgreementThreshold ∧ PositivityStableOrOscillating2 ∧
      DominantDegreeZeroDecisions ∧ PositivityTame2 ∧ NonnegativityUpToOrderFive :=
  have hClassFormBounds : ClassFormCanonical := transfer_class_form_bounds exp_poly_coefficients_unique class_form_decomposition_exists
  have hThreshold6 : ComputableSignAgreementThreshold := sign_threshold_effective hClassFormBounds algebraic_data_bound_effective
  have hSignAux2 : OscillatingWindowEffective := oscillating_window_effective exp_poly_coefficients_unique hClassFormBounds algebraic_data_bound_effective hThreshold6
  classification_of_effective_inputs hThreshold6 stable_threshold_effective hSignAux2 (mult_six_negative_witness_computable hThreshold6 hSignAux2 critical_class_parameters_computable)

theorem classFormExistenceProof : ClassFormExists2 := class_forms_and_positivity.1

theorem classFormCountProof : ClassMultiplicityBound := class_forms_and_positivity.2.1

theorem effectiveSignThresholdProof : ComputableSignAgreementThreshold := class_forms_and_positivity.2.2.1

theorem stableOrOscillatingPositivityProof : PositivityStableOrOscillating2 := class_forms_and_positivity.2.2.2.1

theorem simpleDominantPositivityProof : DominantDegreeZeroDecisions := class_forms_and_positivity.2.2.2.2.1

theorem tamePositivityProof : PositivityTame2 := class_forms_and_positivity.2.2.2.2.2.1

theorem nonnegativity_up_to_order_five : NonnegativityUpToOrderFive := class_forms_and_positivity.2.2.2.2.2.2

end ArithmeticCore.Roth2.Positivity2
