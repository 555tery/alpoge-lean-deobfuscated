/- Reading edition
Assembles lattice bounds, quantitative Witt polynomial estimates, integral and rational
coefficient reductions, and auxiliary polynomial constructions in positive characteristic.
-/

import P.Arithmetic.T.ThetaHeightCoreInputAssembly
import P.Arithmetic.L.LatticeApproximationByCharacterSums
import P.Arithmetic.L.LatticeIndependenceFromDualEstimate
import P.Arithmetic.M.ModularMultiplesLatticeReduction
import P.Arithmetic.P.PolynomialMapModuloStabilizerAssembly
import P.Arithmetic.T.TruncatedInverseIdentityProof
import P.Arithmetic.I.InverseNumeratorWeightBounds
import P.Arithmetic.W.WittPolynomialEvaluationWeightBounds
import P.Arithmetic.W.WittProductCoefficientFiltrations
import P.Arithmetic.Q.QuotientCoefficientBoundProof
import P.Arithmetic.T.TaylorVanishingFromInverseIdentity
import P.Arithmetic.T.TaylorOperatorWeightEstimates
import P.Arithmetic.R.RelationFiltrationsOnJetPolynomials
import P.Arithmetic.P.PowerDerivativeBoundsViaFrobenius
import P.Arithmetic.I.InjectiveWittCoordinateReindexing
import P.Arithmetic.W.WittGeometricInverseAndHomogenization
import P.Arithmetic.W.WittRelationPolynomialExistence
import P.Arithmetic.P.PowerOperatorWeightBounds
import P.Arithmetic.S.SplitGadgetWeightBounds
import P.Arithmetic.D.DerivativePowerMembership
import P.Arithmetic.H.HomogeneousMultiplierMembership
import P.Arithmetic.W.WittRelationPolynomials
import P.Arithmetic.I.IntegralBoundAssemblyInterfaces
import P.Arithmetic.I.IntegralCoefficientHeightAssembly
import P.Arithmetic.W.WeightFiltrationNullLevelLemmas
import P.Arithmetic.F.FrobeniusLiftWeights
import P.Arithmetic.C.ControlledCongruenceIntegers
import P.Arithmetic.I.IntegerPolynomialEvaluationHeightPart2
import P.Arithmetic.S.SmallCoefficientHomogeneousForms
import P.AdditionalResults.I.IntegralCoefficientBoundAssembly
import P.Arithmetic.D.DegreeOneHeightAssembly
import P.Arithmetic.H.HomogenizationByComplementedExponents
import P.Arithmetic.R.RenamedMonomialPolynomialBounds
import P.Arithmetic.R.RationalCommonDenominatorHeightBounds
import P.Arithmetic.P.PrimeClassFactorization
import P.Arithmetic.P.PadicLogarithmSums
import P.Arithmetic.D.DegreeOneWittLiftPolynomial
import P.Arithmetic.A.AuxiliaryPolynomialAssembly
import P.Arithmetic.S.SlopedWittFiltrationAndCarryBounds
import P.Arithmetic.F.FilteredPolynomialTaylorRemainders
import P.Arithmetic.W.WittVanishingAndSuccessorCoefficients
import P.Arithmetic.C.ChartCoefficientFiltration
import P.Arithmetic.F.FilteredImplicitWittExpansion
import P.Arithmetic.C.ChartExchangeCoefficientBounds
import P.Arithmetic.C.ChartVariableNormalization
import P.Arithmetic.W.WeightedWittPowerSubstitution
import P.Arithmetic.C.ChartWeightSeriesNormalization
import P.Arithmetic.C.ChartRowWeightUpperTail
import P.Arithmetic.C.ChartRowWeightLowerTail
import P.Arithmetic.C.ChartWindowCountingFromTailBounds
import P.Arithmetic.S.StagedCommonKernelDimension
import P.Arithmetic.C.ChartTreeEvaluationIdentity
import P.Arithmetic.A.AuxiliaryPolynomialConstraintAssembly

namespace ArithmeticCore.UniformSelection

theorem bounded_lattice_basis : Core.latticeIndependence :=
  Assembly4.box_lattice_existence Assembly4.lattice_point_exists

theorem jump_iterate_property : SplitGadget.QuantitativeInputs :=
  IsSplitGadget.assemble_quantitative_inputs (IsSplitGadget.polynomial_map_of_taylor_properties IsSplitGadget.truncated_inverse_identity IsSplitGadget.inverse_numerator_weight_bounds IsSplitGadget.algebraic_dependence_degree
    IsSplitGadget.witt_product_coeff_bound IsSplitGadget.quotient_coeff_bound_of_weight_bounds IsSplitGadget.taylor_vanishing_of_inverse_identity IsSplitGadget.taylor_pullback_linearity IsSplitGadget.taylor_value_at_one
    IsSplitGadget.flat_approximation_weight_bound IsSplitGadget.taylor_thickening_of_coeff_bounds) IsSplitGadget.witt_coordinate_degree_bound IsSplitGadget.wittLift_degree IsSplitGadget.split_gadget_property_all_levels IsSplitGadget.clear

theorem witt_subspace_of_quantitative_inputs : SplitGadget.wittSubspaceFromQuantitativeInputs :=
  IsSplitGadget.main_statement_of_inputs IsSplitGadget.relation_witt_polynomial_degree_bound IsSplitGadget.power_operator_weight_bound IsSplitGadget.split_gadget_statement IsSplitGadget.derivative_power_membership
    IsSplitGadget.homogeneous_multiplier_membership HasSmallRelation3.field_point_ext_of_base_change

theorem integer_vanishing_of_witt_inputs : SplitGadget.integerVanishingFromWittInputs :=
  HasSmallRelation3.integral_bound_of_components HasSmallRelation3.integral_bound_from_inputs HasSmallRelation3.null_level_three_membership HasSmallRelation3.frobenius_lift_properties HasSmallRelation3.integral_coefficient_power_bound
    HasSmallRelation3.height_eval_bound2 HasSmallRelation3.small_solution_statement

theorem rational_bound_of_integer_vanishing : SplitGadget.rationalBoundFromIntegerVanishing :=
  HasSmallRelation3.degree_one_of_components HasSmallRelation3.integral_coefficient_bound_holds HasSmallRelation3.degree_one_assembly HasSmallRelation3.homogenization_properties HasSmallRelation3.polynomialBound_rename_mul_monomial HasSmallRelation3.common_denominator_bound2
    HasSmallRelation3.rounding_balance_identity HasSmallRelation3.prime_valuation_sum_scaling HasSmallRelation3.height_eval_bound2 HasSmallRelation3.degree_one_lift_statement

theorem auxiliary_polynomials : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], AuxVar.AuxiliaryPolynomials p K :=
  fun p _ K _ _ => AuxVar.auxiliary_polynomials_of_components p K (AuxVar.sloped_witt_filtration_properties p) AuxVar.filtered_taylor_estimate (AuxVar.witt_coeff_formula_of_taylor_estimate p)
    (AuxVar.chartFiltration p K) (AuxVar.implicit_expansion_of_filtration p K) (AuxVar.chart_bounds_of_polynomial_filtration p K) (AuxVar.chart_normalization_properties p K)
    (AuxVar.chartPolynomial p K) (AuxVar.chart_weight_normalization p) (AuxVar.chart_weight_upper_tail_bound p) (AuxVar.chart_weight_lower_tail_bound2 p) (AuxVar.window_counting_of_tail_bounds
    p) (AuxVar.staged_common_kernel_exists K) (AuxVar.chart_tree_evaluation_identity p K) (AuxVar.auxiliary_polynomials_of_inputs p K)

end ArithmeticCore.UniformSelection
