/- Reading edition
Assembles the point-model ingredients bundle from growth properties together with the
proven quotient height, root height, kernel, inverse, parameter elimination, and factor
extraction bounds.
-/

import P.Vojta.P.ProjectiveLevelHypothesisAssemblyPart2
import P.Arithmetic.P.PolynomialQuotientHeightBounds
import P.Arithmetic.I.ImplicitDerivativeHeightEstimates
import P.Arithmetic.P.PolynomialKernelForwardGrowth
import P.Arithmetic.B.BoundedResultantBezoutIdentity
import P.Vojta.F.FactorHeightsViaKroneckerSubstitution
import P.Vojta.P.ParameterRelationsFromPolynomialKernels
import P.Arithmetic.G.GenericRelationFromRegularSystems
import P.Arithmetic.G.GenericLinearFormDerivativeExtraction
import P.Arithmetic.M.MinimalVanishingPolynomialFactor
import P.Arithmetic.E.EffectiveMonicRelationAssembly
import P.Arithmetic.P.PointModelFromMonicGenerator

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
