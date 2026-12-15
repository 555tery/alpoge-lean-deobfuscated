/- Reading edition
Combines auxiliary parameter estimates with iterated growth bounds to derive local
logarithmic sum inequalities for bounded generators and then for ideals.
-/

import P.Arithmetic.E.EffectiveNegativeLocalLogSum
import P.Arithmetic.W.WittSeriesShiftAndReflection
import P.Arithmetic.B.BoundedPseudoDivisionOfMonomials
import P.Arithmetic.E.ExtractBoundedUnivariateDependence
import P.Arithmetic.S.SimpleRootLiftingToWittVectors
import P.Arithmetic.P.PolynomialReductionFromPowerBounds
import P.Arithmetic.W.WeightedEliminationByRemainderMatrices
import P.Arithmetic.L.LiftedBoundsForPolynomialRootRelations
import P.Arithmetic.H.HeightTransferByVariableElimination
import P.Arithmetic.C.CountingBoundedIntegerPolynomials
import P.Arithmetic.S.StageBetaBoundsByPolynomialSubstitution
import P.Arithmetic.S.SharpDegreeWitnessByHeightTransfer
import P.Arithmetic.B.BoundedEliminationOfOneVariable
import P.Arithmetic.B.BoundedEliminationAlongFiniteMaps
import P.Arithmetic.W.WittEvaluationWeightsAndCompatibility
import P.Arithmetic.S.SimpleRootGridIdealMembership
import P.Arithmetic.C.CoordinatewisePolynomialRemainders
import P.Arithmetic.E.EffectiveWittRootExpansions
import P.Arithmetic.E.EliminationOfSecondWittCoordinates
import P.Arithmetic.W.WeightedDivisionInZerothWittCoordinates
import P.Arithmetic.W.WittRemainderVanishingBySpecialization
import P.Arithmetic.E.EffectiveWittFiltrationReduction
import P.Arithmetic.W.WeightedProductsOfLiftedWittRelations
import P.Arithmetic.E.EffectiveDiagonalEstimate
import P.Arithmetic.I.IntegralEvaluationAndChartEstimates
import P.Arithmetic.L.LocalLogSumPointEstimate
import P.Arithmetic.L.LocalEstimatesFromBoundedGenerators
import P.Arithmetic.W.WeightPreservationUnderWittShifts
import P.Arithmetic.L.LinearityOfWittReflection
import P.Arithmetic.W.WittShiftCongruenceViaNilpotentIdeals
import P.Arithmetic.R.ReflectedWittCoefficientWeights
import P.Arithmetic.R.ReflectionEvaluationFromWittShifts
import P.Arithmetic.R.ReflectionReductionBySeriesSubstitution
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.I.ImportedBaseBoundGrowth
import P.Vojta.N.NormHeightsAndWittVanishing
import P.Vojta.S.SpecializationDegreeAndHouseBounds
import P.Vojta.S.SmallResiduesAndIndependentLatticeRows
import P.Vojta.S.SmallHeightTransferStep
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Arithmetic.N.NumberFieldVanishingReductionAssembly
import P.Vojta.A.ArithmeticConsequencesOfHouseBounds
import P.Vojta.L.LogHouseAndIdealElementBounds
import P.Vojta.W.WittInputsAndLatticeCore

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

theorem slope_one_ingredients : AuxiliaryParameterEstimates where
  additionLawsExistIff := growth_closure_properties_hold
  house := QuotientClosure.period_height_bounds
  jump_iterate_property := witt_polynomial_inputs_hold
  hIndependent2 := QuotientClosure.hIndependent2 QuotientClosure.period_height_bounds QuotientClosure.exists_ideal_element_place_upper_bound
  denominator := QuotientClosure.small_height_existence_of_house_bounds QuotientClosure.period_height_bounds
  dual := lattice_core_holds
  wide := TransferCertificate.witt_vanishing_of_relation_bound
  specialize := TransferCertificate.specialization_height_bound_of_lift
  transferCert := TransferCertificate.residues_and_rows_of_lattice_indep
  merge := TransferCertificate.small_height_transfer_step
  power := bounded_monomial_pseudo_division
  extract := exists_bounded_dependent_coordinate
  root := exists_witt_root_of_simple_root3
  matrix3 := polynomial_reduction_of_power_bounds
  determinant := weighted_elimination_of_remainders
  transfer18 := lifted_root_relation_bound
  transfer := height_transfer_of_elimination
  unmatched_card_bound_of_mixing := bounded_polynomial_count_of_lift
  step := stage_beta_coefficient_bound_reduction
  chart2 := sharp_degree_witness_reduction
  reduction11 := elimination_from_filtration_bounds
  projection := finite_map_elimination_of_single_step
  components := witt_eval_weight_and_compatibility
  simple := derivative_sq_mul_mem_relation_ideal
  reduced := eq_zero_of_mem_ideal_of_degree_lt
  polynomial_action := effective_expansion_of_lift
  retraction := (reduction_of_series_properties shift_weight_bound reflection_linearity shift_relation_congruence reflection_weight_of_shift reflection_evaluation_from_shift reduction_from_reflection_properties)
  one := weighted_second_coord_elimination
  zero := weighted_zero_coord_reduction
  normal := normal_form_reduction_of_root_lifting
  kill := filtration_reduction_of_lift
  algebra := weighted_lifted_product_reduction
  diagonal := diagonal_estimate_of_lift
  integral := estimate_of_projection_chart_diagonal
  point := point_estimate_of_unit_adjustment

theorem bounded_generator_log_sum_seven_jumps :
    IsWittGluingLogBound (jump2^[7] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
  place_sum_bound_iterate slope_one_ingredients (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1
    (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).2

theorem negative_local_log_sum_eight_jumps :
    NegativeLocalLogSumBound (jump2^[8] (importedBaseBound E.importedConstantZero importedBlockSize)) :=
  local_log_sum_bound_of_prime_selection slope_one_ingredients (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1
    (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).2

theorem ideal_local_log_sum_estimate :
    ArithmeticCore.FrobeniusProjectiveFiltration.LocalLogSumBound :=
  local_estimate_of_bounded_generators QuotientClosure.period_height_bounds _ (iterated_lift_and_lift_jump_iterates growth_closure_properties_hold
    (baseBound_properties E.importedConstantZero importedBlockSize uniform_integer_vanishing number_field_vanishing_reduction).1 7 0).2.1 bounded_generator_log_sum_seven_jumps

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
