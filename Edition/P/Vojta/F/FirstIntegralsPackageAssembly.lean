/- Reading edition
Instantiates the first-integral construction for row transforms by combining the
ultraproduct evaluation homomorphism, rational-place, and derivation-expansion packages.
-/

module
public import P.Vojta.C.CommutingFramesAndRowTransformInvariance
public import P.Vojta.L.LeadingTermsOfDerivationWords
public import P.Vojta.W.WronskianFromConstantIndependence
public import P.Vojta.D.DerivationConstantsAndIndependence
public import P.Vojta.P.PolynomialModelsForIteratedDerivatives
public import P.Vojta.S.SmallAuxiliaryRelationsForDerivatives
public import P.Vojta.V.VolumeStabilizationFromBoundedRows
public import P.Vojta.L.LocalBoundsForLogDualDerivatives
public import P.Vojta.V.VanishingOrderViaLocalVolumes
public import P.Vojta.W.WronskianNonvanishingAndFirstIntegrals
public import P.Vojta.R.RationalPlacesProductFormulaFacts
public import P.Vojta.A.AdmissibleLogDerivativeVolumes
public import P.Vojta.R.RationalPlaceLogSumBounds
public import P.Vojta.U.UltraproductFoundationsPackage

@[expose] public section

namespace ArithmeticCore.V.AbcCriteria.Main9

open ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.AbcCriteria.stages2 in
theorem first_integrals_of_row_transforms2 : FirstIntegralCriterion :=
  first_integrals_of_row_transforms place_residue_properties degree_estimates (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).1 place_properties
    (volume_limit_of_derivation_expansion place_residue_properties place_properties (derivation_consequences_of_uniqueness LogJacobianBounds.derivation_eq_zero_of_basis).1) (product_formula_sum place_residue_properties place_properties)
    row_transform_span_invariance weighted_leading_term_expansion wronskian_criterion derivative_monomial_polynomial_model lift_of_expansion_and_residues const_independence_of_expansion
    lift_residue_condition volume_stabilization_step place_bound_of_volume_limit vanishing_order_bound_step first_integrals_from_row_transforms_step

end ArithmeticCore.V.AbcCriteria.Main9
