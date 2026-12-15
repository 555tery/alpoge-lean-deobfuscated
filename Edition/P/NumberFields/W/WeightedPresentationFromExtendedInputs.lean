/- Reading edition
Supplies the arithmetic encoding, approximation, denominator clearing and additional
structural inputs required to construct weighted presentations through the extended
assembly theorem.
-/

import P.NumberFields.W.WeightedPresentationWithShiftFlags
import P.NumberFields.B.BinaryPlaceTraceDualConstructionPart2
import P.NumberFields.T.TraceIntegralityAndApproximationCounts
import P.NumberFields.C.CountingIntegersOfBoundedHouse
import P.NumberFields.B.BoundedTraceIntegralCosetCover
import P.NumberFields.I.IdealPointCountInArchimedeanBoxes
import P.NumberFields.T.TraceApproximationCountByCosets
import P.NumberFields.T.TraceApproximationMultiplierIdeal
import P.NumberFields.C.CodifferentHouseLowerBound
import P.NumberFields.S.SimultaneousDenominatorClearing
import P.NumberFields.B.BoundedMultilinearResidueEncoding
import P.NumberFields.D.DyadicProductsAndBoundedRemainders
import P.NumberFields.I.IntegerKernelApproximationByRounding
import P.NumberFields.P.ParameterChoiceInequalitiesPart2
import P.NumberFields.W.WeightedTaylorAndProductEstimates
import P.NumberFields.S.ShiftedPresentationBounds
import P.NumberFields.W.WeightedSquarefreeValueRepresentation
import P.NumberFields.B.BoundedSquarefreeKernelRelationsPart2
import P.NumberFields.W.WeightedPolynomialRelationsFromTaylor
import P.NumberFields.B.BoundedIntegralBasisTraceDual
import P.NumberFields.L.LinearTaylorRelationFromMatrix
import P.NumberFields.P.PolynomialWeightBoundLaws
import P.NumberFields.C.CubicScalingForTaylorGeneration
import P.NumberFields.M.MaximalIdealGeneratorsOverIntegers
import P.NumberFields.L.LocalGeneratorsFromPolynomialEvaluation
import P.NumberFields.T.TaylorVanishingAndEquationIdealPowers
import P.NumberFields.S.SingleDegreeTaylorElimination
import P.NumberFields.T.TraceInterpolationPolynomials
import P.NumberFields.I.IteratedTaylorCoefficientElimination
import P.NumberFields.B.BoundedUniformizersAndLinearTaylorRelations
import P.NumberFields.B.BoundedTaylorShearConstruction
import P.NumberFields.T.TruncatedInversionOfShearedSubstitutions
import P.NumberFields.W.WeightedPolynomialImplicitIteration
import P.NumberFields.C.ConsequencesOfPointReduction
import P.NumberFields.W.WeightedTriangularityOfSubstitutedProducts
import P.NumberFields.D.DyadicJetSubstitutionEstimates
import P.NumberFields.B.BoundedExponentOrderProperties
import P.NumberFields.T.TruncatedSubstitutionAndShiftEstimates
import P.NumberFields.W.WeightedShiftFlagsFromProfileSubstitution
import P.NumberFields.W.WeightedCoefficientExtensionAndShifts
import P.NumberFields.W.WeightedPresentationViaShiftFlags

namespace ArithmeticCore.NumberFields

theorem encoding_and_denominator_properties : WeightedPresentationInputs where
  code := exists_bounded_squarefree_trace_duals
  numerator7 := assemble_approximation_count_bound house_count_lower_bound exists_bounded_trace_integral_cover ideal_box_count_upper_bound trace_approx_count_le_cover_mul (trace_multiplier_ideal_of_house_bound trace_integral_house_lower_bound)
  denominator := bounded_denominator_clearing
  finite := exists_bounded_residue_encoding
  infinite := exists_bounded_squarefree_remainder
  kernel := integer_kernel_approximation
  jacobianMatrix := parameter_choice_assembly2
  dual_final_assembly := weighted_polynomial_estimates
  extend := bounded_presentation_of_shift
  value := bounded_value_lift_of_presentation
  generators := bounded_kernel_relations
  result := weighted_relations_of_taylor_bounds exists_bounded_trace_dual_basis linear_taylor_relation polynomial_weight_bound_laws
  conductor := taylor_generation_cubic_scaling
  maximal := maximal_generators_over_prime
  base17 := local_generators_of_surjective_aeval
  power := taylor_vanishing_of_generator_property
  symbol := taylor_elimination_step_assembly
  germs := trace_interpolation_polynomial_exists
  jets := bounded_taylor_lift_assembly
  integral3 := bounded_linear_taylor_relations
  normal := bounded_taylor_shear_data
  inverse := exists_truncated_shear_inverse
  parameter := bounded_implicit_approximation
  small := derive_from_point_reduction
  monomial := coeff_aeval_prod_of_not_related
  shift := dyadic_jet_substitution_assembly
  order := bounded_exponent_order
  flag := assemble_truncated_shift_estimates
  construct_replicated_shift_flag := replicated_shift_flag_reduction
  presentation := bounded_presentation_reduction
  data := weighted_presentation_reduction

theorem bound_of_encoding_properties : weightedPresentationStatement := weighted_presentation_of_inputs encoding_and_denominator_properties

end ArithmeticCore.NumberFields
