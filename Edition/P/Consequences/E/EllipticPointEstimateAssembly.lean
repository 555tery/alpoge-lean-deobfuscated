/- Reading edition
Combines local subtraction properties, radical estimates and bounded-height point counts
to derive several conditional bounds for elliptic curve points.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap
public import P.Consequences.C.ConditionalHeightChainAssemblies
public import P.Consequences.C.CanonicalHeightConstruction
public import P.Consequences.P.ProjectiveDuplicationForShortCurves
public import P.Consequences.D.DuplicationMapGcdDiscriminantBound
public import P.Consequences.I.IteratedDuplicationLinearIndependence
public import P.Consequences.B.BinaryFormEvaluationDeterminants
public import P.Consequences.D.DivisionDeterminantPrimePower
public import P.Consequences.D.DuplicationMapCoprimeAtGoodPrimes
public import P.Consequences.D.DuplicationDeterminantPadicDivisibility
public import P.Consequences.N.NonsingularReductionUnderSubtraction
public import P.Consequences.S.SingularReductionDepthAndSlopeClasses
public import P.Consequences.F.FourMultiplesAndSingularReduction
public import P.Consequences.P.PadicTranslationOfLocalPointConditions
public import P.Consequences.S.ShortWeierstrassRescalingEquivalence
public import P.Consequences.F.FourthSixthPrimitiveReduction
public import P.Consequences.R.RationalWeierstrassPointEquivalence
public import P.Consequences.R.RationalAffineHeightComparison
public import P.Consequences.M.MinimalModelCommonScale

@[expose] public section

namespace ArithmeticResults

theorem local_point_properties : NonsingularReductionClosedUnderSub ∧ FactorialMultipleNonsingular ∧ TwelveMultipleNonsingular :=
  reduction_properties_of_local sub_avoids_singular_reduction reduction_bound_of_sub_closed
    four_multiples_of_subgroup_condition padic_point_results_of_valuation

theorem derive_auxiliary_point_estimate (hA : DuplicationBoundHolds)
    (hComparison13 : CanonicalNaiveComparisonStep) : HeightDifferenceStatement :=
  hComparison13 canonicalHeight_properties.1 projective_x_duplication dupMap_gcd_dvd_four_mul_disc hA

theorem derive_uniform_point_estimate (hA : DuplicationBoundHolds) (hU : DeterminantBoundStep)
    (hP : BadPrimeSumStep) : BadPrimeSumBound baseExponent2 :=
  hP canonicalHeight_properties.1 projective_x_duplication dupMap_gcd_dvd_four_mul_disc (hU hA dupMap_gcd_dvd_four_mul_disc)
    (det_valuation_bound_of_gcd_bound dupMap_gcd_dvd_four_mul_disc) (evaluation_det_of_independence
        duplication_products_linearIndependent)
    prime_pow_dvd_det not_prime_dvd_dupMap_gcd_nonsingular

theorem point_bound_of_height_count (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (hCount4 : BoundedHeightPointCount) (hLAux3 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep) : HeightLowerBoundStatement := fun K hK ↦
  hE K (hL K canonicalHeight_properties.2.1 (derive_uniform_point_estimate hA hU hP)
      local_point_properties.2.1 local_point_properties.2.2 (hS K hK))
    (hLAux3 (derive_auxiliary_point_estimate hA hComparison13) canonicalHeight_properties.2.1 hCount4)

theorem point_bound_of_additional_estimate (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (hCount4 : BoundedHeightPointCount) (hLAux3 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep) (hD : ScaledLowerBoundStep) : DiscHeightLowerStatement :=
  fun K hK ↦ hD _ (point_bound_of_height_count hA hComparison13 hU hP hS hL hCount4 hLAux3 hE K hK)

theorem reduced_bound_of_local_point_count (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hCount4 : BoundedHeightPointCount) (hT : TorsionOrderStep)
    (hR : TorsionCountStep) : TorsionOrderStatement := fun K hK ↦
  hR _ rat_points_rescale_addEquiv exists_fourth_sixth_primitive_pair
    (hT K canonicalHeight_properties.2.2.2 (derive_auxiliary_point_estimate hA hComparison13)
      (derive_uniform_point_estimate hA hU hP) local_point_properties.1 local_point_properties.2.1
      local_point_properties.2.2 (hS K hK) hCount4)

theorem explicit_bound_of_reduced_count (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hCount4 : BoundedHeightPointCount) (hT : TorsionOrderStep)
    (hR : TorsionCountStep) (hC : TorsionCardStep) :
    TorsionCardStatement := fun K hK ↦
  hC _ projective_x_duplication (reduced_bound_of_local_point_count hA hComparison13 hU hP hS hCount4 hT hR K hK)

theorem combined_point_bound_of_estimates (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (hCount4 : BoundedHeightPointCount) (hLAux3 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep) (hT : TorsionOrderStep)
    (hR : TorsionCountStep) (hC : TorsionCardStep)
    (hI : PointCountStep) : PointCountStatement := fun K c hK hc ↦
  hI c (heightDenominator K) (torsionCardConstant K) hc
    (point_bound_of_height_count hA hComparison13 hU hP hS hL hCount4 hLAux3 hE K hK)
    (derive_auxiliary_point_estimate hA hComparison13) canonicalHeight_properties.2.2.1 canonicalHeight_properties.2.1
    (explicit_bound_of_reduced_count hA hComparison13 hU hP hS hCount4 hT hR hC K hK)

theorem point_bound_of_minimality_estimates (hA : DuplicationBoundHolds) (hComparison13 : CanonicalNaiveComparisonStep)
    (hU : DeterminantBoundStep) (hP : BadPrimeSumStep) (hS : BadPrimeLogStep)
    (hL : LargeHeightStep) (hCount4 : BoundedHeightPointCount) (hLAux3 : UniformLowerBoundStep)
    (hE : CombinedLowerBoundStep) (hSM : ShortFormTransferStep)
    (hMin : MinimalModelLowerBoundStep) : MinimalModelStatement := fun K hK ↦
  hMin _ (point_bound_of_height_count hA hComparison13 hU hP hS hL hCount4 hLAux3 hE K hK)
    (hSM minimal_model_common_scale_bound exists_rational_point_equiv_affine_x) canonicalHeight_properties
    affine_log_height_difference_bounded

end ArithmeticResults
