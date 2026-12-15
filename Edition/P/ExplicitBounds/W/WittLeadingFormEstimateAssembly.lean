/- Reading edition
Combines translation invariance, lower bounds on support weights, triangular coefficient
identities and Witt evaluation formulas to obtain a representation for selected leading
coefficients.
-/

import P.ExplicitBounds.P.PolynomialGrowthIterationBounds
import P.ExplicitBounds.S.SlotWeightTailEstimate
import P.ExplicitBounds.W.WeightedLatticeCountingBounds
import P.ExplicitBounds.W.WittNewtonLiftPolynomials
import P.ExplicitBounds.N.NewtonReductionInstantiation
import P.ExplicitBounds.W.WittLeadingComponentPullback
import P.ExplicitBounds.W.WeightedWittTaylorExpansion
import P.ExplicitBounds.W.WeightedWittImplicitApproximation
import P.ExplicitBounds.M.ModularImplicationAssembly
import P.ExplicitBounds.W.WittLeadingComponentTangentInvariance
import P.ExplicitBounds.W.WittScalingAndWeightExtraction
import P.ExplicitBounds.T.TriangularWittLeadingCoefficients
import P.ExplicitBounds.W.WittScaledComponentWeightFiltration
import P.ExplicitBounds.W.WeightedTensorChartNormalization
import P.ExplicitBounds.P.PrimeLevelWeightInstances
import P.ExplicitBounds.U.UnitShiftWittReduction
import P.ExplicitBounds.C.CoprimeExponentWittReduction
import P.ExplicitBounds.W.WeightedFrobeniusMonomialSubstitution
import P.ExplicitBounds.T.TeichmullerAndHomogenizationLemmas

section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

theorem growth_iterate_estimates : GrowthProperties := growth_properties_hold

theorem chart_weight_lower_tail_bound : chartWeightDoubleExponentialLowerTail := slot_weight_tail_bound

theorem exists_weight_cutoff_count_bound : chartWeightCountingInequality :=
  weighted_count_bound_holds lattice_weight_estimate chart_weight_lower_tail_bound

theorem exists_witt_chart_recovery : boundedWittJacobianInversion := newton_lift_polynomials_exist

theorem exists_weighted_auxiliary_polynomial : weightedAuxiliaryPolynomialExistence :=
  newton_reduction_assembled
    (fun p _ K _ _ => ⟨witt_substitution_holds p K,
      Construction6.weighted_frobenius_substitution p K Construction6.weighted_homogenization_eval,
      Construction6.coprime_exponent_reduction p K (Construction6.teichmuller_normalization p) Construction6.weighted_homogenization_eval,
      Construction6.unit_shift_reduction p K (Construction6.teichmuller_normalization p) Construction6.weighted_homogenization_eval⟩)
    exists_weight_cutoff_count_bound exists_witt_chart_recovery

theorem leading_form_of_base_supplement : perturbationInitialFormFormula := witt_leading_component_pullback

theorem base_supplement_chain_rule : weightedPerturbationChainRule := witt_taylor_substitution

theorem exists_witt_implicit_approximation : regularSystemPerturbationLifting :=
    witt_approximation_of_base_supplement base_supplement_chain_rule

theorem tangent_condition_of_approximation : genericRelationPerturbationLifting :=
    derived_implication_holds exists_witt_implicit_approximation

theorem degreeBounds : ShiftedCoordinateSubmoduleDescent :=
    witt_tangent_invariance_step base_supplement_chain_rule leading_form_of_base_supplement

theorem leading_form_support_weight_lower : normalSlotDegreeLowerBound :=
    weighted_witt_expansion_bound base_supplement_chain_rule leading_form_of_base_supplement
    exists_witt_implicit_approximation

theorem triangular_leading_coeff_formula : Basic2 := triangular_witt_coeff_of_max_degree

theorem leading_coeff_chart_representation : rescaledCoefficientRepresentation :=
    witt_scaled_component_weight_step base_supplement_chain_rule leading_form_of_base_supplement

theorem selected_leading_coeff_representation : adaptedBasisAuxiliaryFormula :=
  tensor_bound_of_chart_normalization degreeBounds leading_form_support_weight_lower triangular_leading_coeff_formula
      leading_coeff_chart_representation

end ArithBounds.ProjectiveEstimates.OrderedLevels
