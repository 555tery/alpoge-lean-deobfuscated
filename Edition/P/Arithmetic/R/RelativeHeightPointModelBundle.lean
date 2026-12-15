/- Reading edition
Packages growth properties alongside the forward-step quotient height, root height,
kernel, inverse, regular-system elimination, and factor extraction theorems into the
point-model ingredients structure.
-/

import P.Vojta.P.PointModelsAtSuccessiveGrowthLevels
import P.Arithmetic.F.ForwardStepHeightAndKernelBounds
import P.Arithmetic.B.BoundedInverseAndGenericRelations
import P.Vojta.K.KroneckerSubstitutionFactorHeightBounds
import P.Vojta.R.RegularSystemParameterRelations
import P.Arithmetic.D.DerivativeExtractionAndSubstHeights
import P.Arithmetic.M.MinimalFactorAndRegularLift
import P.Arithmetic.M.MonicGeneratorExtractionAssembly

namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open ArithmeticCore.V.FourPointHypotheses

theorem point_model_ingredients_of_growth_properties (additionLawsExistIff : GrowthIterationProperties) : ProjectiveModelInputs where
  additionLawsExistIff := additionLawsExistIff
  height := quotient_height_bound_after_forward_step
  root := implicit_derivative_height_bound_forward
  kernel := bounded_polynomial_kernel_after_forward_step
  inverse := bounded_inverse_at_root_after_forward_step
  parameters := parameter_relation_from_kernel
  factor := divisor_height_bound
  generator := effective_monic_relation2 linear_form_relation_of_system_elimination linear_form_derivative_recovery
      exists_minimal_relation_divisor
  model := ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds.point_model_from_relative_height_bounds

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
