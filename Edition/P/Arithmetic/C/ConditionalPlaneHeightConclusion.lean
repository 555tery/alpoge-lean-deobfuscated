/- Reading edition
Combines the bounded plane model construction, local estimates and adapted generator
reduction to derive the final height conclusion under the remaining auxiliary hypothesis.
-/

import P.Arithmetic.B.BivariatePolynomialHouseNorm
import P.Arithmetic.F.FinitePlaceBoundsAndIntegrality
import P.Arithmetic.L.LocalDerivativeLeadingTermCancellation
import P.Arithmetic.P.PoleClearingByDifferentialOperators
import P.Arithmetic.B.BoundedRamifiedUniformizerQuotient
import P.Arithmetic.S.ShiftedDerivativeNormDenominator
import P.Arithmetic.D.DerivativeNormAndPolynomialData
import P.Arithmetic.B.BoundedGaussianFiltrationModel
import P.Arithmetic.P.PoleClearingNumeratorBound
import P.Arithmetic.A.AdaptedGeneratorFromLocalEstimates
import P.Arithmetic.I.IntegralElementCharacteristicEquation
import P.Arithmetic.P.PolynomialDataHeightAssembly
import P.Arithmetic.P.PlaneModelHeightBoundReduction

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

theorem plane_height_bound_of_auxiliary (h : ControlledApproximation.ExplicitCurveHeightBound) : UniformPointCoordinateBounds :=
  height_bound_of_plane_model_reduction (polynomial_data_from_model_bounds bounded_plane_model_exists2
      (ramified_place_uniformizer_representation) (adapted_generator_reduction finite_place_bounds_and_integrality
      local_derivative_estimate (pole_clearing_from_local_derivative local_derivative_estimate)
    ramified_place_uniformizer_representation iterated_derivative_numerator_bound) bounded_integral_generator_equation
        exists_shift_large_norm_denominator planeModelNormBound_holds) h

end ArithmeticCore.PlaneModel2
