/- Reading edition
Packages the component proofs into a single reduction that yields the rational pairing
exclusion statement from three arithmetic hypotheses.
-/

module
public import P.Arithmetic.M.MonicNormalizationByRationalShear
public import P.Arithmetic.L.LocalRootSeriesApproximation
public import P.Arithmetic.R.ReciprocalNodeApproximationBound
public import P.Arithmetic.R.RootlessRationalSpecializations
public import P.Arithmetic.S.SurjectivityAndRelativeAlgebraicClosure
public import P.Arithmetic.I.IntegralBasesAndDifferentialsAtInfinity
public import P.Arithmetic.W.WronskianCriterionOverConstants
public import P.Arithmetic.G.GenericFiberDerivationAndConstants
public import P.Arithmetic.W.WronskianSeparatingCoefficients
public import P.Arithmetic.A.AlgebraicResiduesAtInfinity
public import P.Arithmetic.I.IntersectionRankViaNormDegree
public import P.Arithmetic.F.FormalTaylorHomomorphism
public import P.Arithmetic.S.SecondPointViaLocalIntersectionRank
public import P.Arithmetic.B.BoundedFamiliesAndRationalCollisions
public import P.Arithmetic.F.FinitenessOfSingularFibers
public import P.Arithmetic.S.SmoothPolynomialBezoutIdentity
public import P.Arithmetic.S.SpecializationOfDifferentialsAtInfinity
public import P.Arithmetic.G.GoodFiberJacobianReduction
public import P.Arithmetic.A.AlgebraicClosureDerivationAndValuationLift
public import P.Arithmetic.U.UniformizerFromValuationPowerBounds
public import P.Arithmetic.V.ValuationFramesAndLogJacobians
public import P.Arithmetic.V.VerticalLogJacobianExpansion
public import P.Arithmetic.H.HorizontalLogJacobianExpansion
public import P.Arithmetic.C.CubicCoverRegularityByValuationCases
public import P.Arithmetic.C.CubicExtensionDifferentialModel
public import P.Arithmetic.I.IndependenceFromTranscendentalRatio
public import P.Arithmetic.C.CubeTwistFinitenessViaNumberFields
public import P.Arithmetic.R.RationalCurveImageTrichotomy
public import P.Arithmetic.C.CubicSubstitutionClassRigidity
public import P.Arithmetic.C.CubeTwistFinitenessObstructsBijection

@[expose] public section

namespace ArithmeticCore.Deduction2.RationalValues2

theorem rational_values_reduction_inputs : RationalValuesReductionInputs where
  monic_bijection_reduction := monic_bijection_reduction
  local_root_approx := local_root_approx
  short_interval_approximation_bound := short_interval_approximation_bound
  rootless_specialization := rootless_specialization
  surjectivity_to_closed := surjectivity_to_closed
  integral_to_generic_fiber_dichotomy := integral_to_generic_fiber_dichotomy
  wronskian_criterion3 := wronskian_criterion3
  generic_fiber_derivation := generic_fiber_derivation
  separating_coeffs_of_wronskian := separating_coeffs_of_wronskian
  algebraic_residue_at_infinity := algebraic_residue_at_infinity
  intersection_rank_at_infinity := intersection_rank_at_infinity
  taylor := derivation_taylor_hom_exists
  second_point_from_intersection_rank := second_point_from_intersection_rank
  bounded_family_reduction2 := bounded_family_reduction2
  finite_singular_fibers := finite_singular_fibers
  simple := monic_smooth_derivative_bezout
  finite_exceptional_differential_fibers := finite_exceptional_differential_fibers
  good_fiber_reduction := good_fiber_reduction
  lift := lift
  exists_uniformizer_with_algebraic_generation := exists_uniformizer_with_algebraic_generation
  matAct := matAct
  vertical_expansion := vertical_expansion
  horizontal_expansion_reduction := horizontal_expansion_reduction
  cubic_cover_regularity_reduction := cubic_cover_regularity_reduction
  cover := generic_cubic_cover_exists
  independent := isCompositum_of_pair
  cube_twist_finiteness_reduction := cube_twist_finiteness_reduction
  curve_image_trichotomy := curve_image_trichotomy
  cubic_substitution_rigidity := cubic_substitution_rigidity
  nonbijectivity_reduction := nonbijectivity_reduction

theorem no_rat_pairing_of_inputs : RegularFormsPointFiniteness → LogDerivativeIntegralityUnderAlgebraicity → FunctionFieldIntegralDichotomy → NoPolynomialRationalPairing :=
  rational_values_reduction_inputs.top

end ArithmeticCore.Deduction2.RationalValues2
