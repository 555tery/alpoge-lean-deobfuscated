/- Reading edition
Defines growth bounds using excess complexity and combines specialization, logarithmic
form descent and integral difference transfer to derive further logarithmic cotangent
estimates.
-/

import P.Arithmetic.L.LogCotangentSpecializationAndDescent
import P.Consequences.I.IncidenceBoundTransfer
import P.Consequences.S.SummedCoefficientHeightBounds
import P.Consequences.V.ValuationControlledAlgebraExtension
import P.Consequences.S.SpecialisationOfDifferentialRelationsPart2
import P.Consequences.G.GenericPointTranslationAndNonvanishing
import P.Consequences.I.IntegralDifferencesFromChartEquations
import P.Consequences.P.PointBoundsAndFieldReduction
import P.Consequences.S.SpecialisationOfValuationCovers
import P.Consequences.F.FieldOfDefinitionOfSubgroupCoordinates
import P.Consequences.J.JumpIterateGrowthLifts
import P.Consequences.L.LogJacobianTuplesAndHeightControl
import P.Consequences.S.SimultaneousNonintegralSpecialisations
import P.Consequences.D.DenseSubgroupCriterionViaIntegrality
import P.Consequences.F.FiniteCosetCoverByPrimeIdealReduction

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

def excessGrowthFactor (g : ℕ) : ℕ := 3 * ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst (eliminationGrowthBound g)

def degreeAdjustedExcessBound (g d : ℕ) : ℕ :=
  growthValue (ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst) (eliminationGrowthBound g) d +
    ArithmeticCore.V.Vojta.jump2^[4] importedVojtaConst (eliminationGrowthBound g) * eliminationGrowthBound g * d

theorem excess_bound_of_specialization : UniformPointHeightBound2 excessGrowthFactor degreeAdjustedExcessBound :=
  transfer_bound_via_incidence specialisation_affine_closed _ _ four_jump_log_cotangent_estimate

theorem scaled_excess_complexity_bound : UniformDifferenceHeightBound2 (fun g =>
    excessGrowthFactor (eliminationGrowthBound g) * eliminationGrowthBound g ^ 4)
    fun g d => degreeAdjustedExcessBound (eliminationGrowthBound g) d + excessGrowthFactor (eliminationGrowthBound g) *
        eliminationGrowthBound g ^ 5 * d :=
  coefficient_height_reduction_holds _ _ excess_bound_of_specialization

theorem integral_log_form_descent : IntegralDifferentialDescent :=
  field_reduction_of_point_bounds log_form_combination_descent integral_difference_transfer
      (specialise_differential_relations valuation_controlled_extension) generic_point_translate_cover

theorem log_cotangent_auxiliary_consequence : SimultaneousNonintegrality2 := simultaneous_nonintegrality
    (log_jacobian_height_bound2 effective_constant_bound_holds)

theorem abelian_coset_estimate_of_inputs : LogFiniteCosetDecomposition :=
  derive_finite_coset_cover _ (dense_subgroup_log_form_criterion (derivation_field_of_no_exact_forms
      exact_log_form_combination_vanishes) integral_log_form_descent specialise_valuation_cover
      integral_difference_transfer
    fg_subgroup_field_of_definition log_cotangent_auxiliary_consequence) specialisation_affine_closed

end ArithmeticCore.Effective.LogCotangent2
