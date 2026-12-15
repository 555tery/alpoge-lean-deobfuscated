/- Reading edition
Verifies the bundled encoding and denominator hypotheses using bounded trace duals and
approximation estimates, then applies the assembly theorem to obtain weighted
presentations.
-/

import P.NumberFields.W.WeightedPresentationFromJetData
import P.NumberFields.B.BinaryPlaceTraceDualConstructionPart3
import P.NumberFields.T.TraceIntegralityAndApproximationCountsPart2
import P.NumberFields.C.CountingIntegersOfBoundedHousePart2
import P.NumberFields.B.BoundedTraceIntegralCosetCoverPart2
import P.NumberFields.I.IdealPointCountInArchimedeanBoxesPart2
import P.NumberFields.T.TraceApproximationCountByCosetsPart2
import P.NumberFields.T.TraceApproximationMultiplierIdealPart2
import P.NumberFields.C.CodifferentHouseLowerBoundPart2
import P.NumberFields.S.SimultaneousDenominatorClearingPart2
import P.NumberFields.B.BoundedMultilinearResidueEncodingPart2
import P.NumberFields.D.DyadicProductsAndBoundedRemaindersPart2
import P.NumberFields.I.IntegerKernelApproximationByRoundingPart2
import P.NumberFields.P.ParameterChoiceInequalitiesPart3
import P.NumberFields.W.WeightedTaylorAndProductEstimatesPart2
import P.NumberFields.S.ShiftedPresentationBoundsPart2
import P.NumberFields.W.WeightedSquarefreeValueRepresentationPart2
import P.NumberFields.B.BoundedSquarefreeKernelRelationsPart3
import P.NumberFields.W.WeightedPolynomialRelationsFromTaylorPart2
import P.NumberFields.B.BoundedIntegralBasisTraceDualPart2
import P.NumberFields.L.LinearTaylorRelationFromMatrixPart2
import P.NumberFields.P.PolynomialWeightBoundLawsPart2
import P.NumberFields.M.MaximalIdealGeneratorsOverIntegersPart2
import P.NumberFields.L.LocalGeneratorsFromPolynomialEvaluationPart2
import P.NumberFields.T.TaylorVanishingAndEquationIdealPowersPart2
import P.NumberFields.S.SingleDegreeTaylorEliminationPart2
import P.NumberFields.T.TraceInterpolationPolynomialsPart2
import P.NumberFields.I.IteratedTaylorCoefficientEliminationPart2
import P.NumberFields.U.UnimodularProfileGroupingForShiftFlags
import P.NumberFields.W.WeightedCoefficientExtensionAndShiftsPart2
import P.NumberFields.W.WeightedPresentationViaTruncatedConstants

namespace ArithmeticCore.NumberFields

theorem encoding_and_denominator_properties : WeightedPresentationTheory where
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
  hPowerJet := weighted_relations_of_taylor_bounds exists_bounded_trace_dual_basis linear_taylor_relation polynomial_weight_bound_laws
  maximal := maximal_generators_over_prime
  base17 := local_generators_of_surjective_aeval
  power := taylor_vanishing_of_generator_property
  symbol := taylor_elimination_step_assembly
  germs := trace_interpolation_polynomial_exists
  jets := bounded_taylor_lift_assembly
  construct_replicated_shift_flag := replicated_shift_flag_reduction
  presentation := bounded_presentation_reduction
  data := weighted_presentation_reduction

theorem bound_of_encoding_properties : weightedPresentationStatement := weighted_presentation_of_inputs encoding_and_denominator_properties

end ArithmeticCore.NumberFields
