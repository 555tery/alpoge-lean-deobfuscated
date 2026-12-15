/- Reading edition
Defines the bundle of base ingredients and a chain of implication steps, each deriving a
geometric or arithmetic input from earlier ones, ending in explicit height bounds for
families.
-/

import P.GeometricBounds.A.AbcConsequenceAssembly
import P.Curves.N.NodalFamiliesAndRelativeHeightBounds

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily

structure BaseIngredients : Prop extends ArithmeticPrerequisites, SectionHeightResults where
  exists_local_sheets_of_covering : ComplexParametrization
  basicInput : CurveMassEqEmbeddingMass
  powers : PluriformBasis
  chain : LocalCriterion
  local_parameter_exists : LocalPluriformParameterExistence
  pointAbove : ExpansionParameterAndValueCriteria
  baseChange7 : CurveFunctionFieldBaseChange
  coneInput2 : MilnorWood2.ArithmeticModel.HeightBaseChange2

theorem weighted_copy_family_properties (s : SectionHeightReductions) (b : ArithmeticPrerequisites) (h : MilnorWood2.ArithmeticModel.HeightBaseChange2) : BaseIngredients :=
  ⟨b, s.top b, s.beta3 b (s.alpha3 b), s.delta9 b, s.epsilon5 b, s.zeta5 b, s.iota b (s.epsilon5 b),
    s.mu4 b, s.omicron b, h⟩

def PresentationDerivationStep : Prop := BaseIngredients → JacobianDerivationExists
def DerivationUniquenessStep : Prop := BaseIngredients → JacobianDerivationUniqueUpToScalar
def DerivationSpanStep : Prop := BaseIngredients → JacobianDerivationStableUnderSnoc
def DerivationKernelStep : Prop := BaseIngredients → JacobianDerivationPermutationSign
def JacobianDerivationStep : Prop := BaseIngredients → JacobianDerivationExists → JacobianDerivationUniqueUpToScalar → JacobianDerivationStableUnderSnoc → JacobianDerivationPermutationSign → JacobianDerivationExistenceAndSpan
def DualisingDerivationIdentityOfGeometry : Prop := BaseIngredients → BoundedLinearSystemSolution
def CotangentStep : Prop := BaseIngredients → IndependentDerivationsAtDualisingZero
def TangentStep : Prop := BaseIngredients → DerivationDependence
def SmoothnessCriterionStep : Prop := BaseIngredients → SmoothLocusOfJacobianDerivation
def PlaneCurveChartStep : Prop := BaseIngredients → JacobianDerivationExists → StandardSmoothDualisingDerivation
def AtlasCoverStep : Prop := BaseIngredients → JacobianIdealSelfGenerated
def NodeIdentitiesStep : Prop := BaseIngredients → JacobianDerivationExists → NodeIdentities2
def DeterminantBoundStep2 : Prop := BaseIngredients → QuasiFiniteFiberDegreeBound
def CramerQuotientChainStep : Prop := BaseIngredients → BoundedLinearSystemSolution → QuasiFiniteFiberDegreeBound → JacobianFiberDegreeBound
def IrreducibilityInputStep : Prop := BaseIngredients → StandardSmoothCurveLocalDomain
def UltraproductFieldStep : Prop := BaseIngredients → UltraproductExistsAndFunctorial
def UltraproductPolynomialStep : Prop := BaseIngredients → UltraproductPolynomialTransfer
def UltraproductAlgebraicStep : Prop := BaseIngredients → UltraproductIntermediateFieldTransfer
def UltraproductTranscendenceStep : Prop := BaseIngredients → UltraproductTranscendenceTransfer
def UltraproductDegreeStep : Prop := BaseIngredients → AlgebraicElementsInCompositum
def UltraproductFieldDegreeStep : Prop := BaseIngredients → UltraproductIntermediateFieldTransfer → UltraproductTranscendenceTransfer → AlgebraicElementsInCompositum → UltraproductAlgebraicInCompositum
def TwoGeneratorTranscendenceStep : Prop := BaseIngredients → PlanePresentationTranscendence
def minimalVectorStep : Prop := BaseIngredients → TwoElementRelation
def ConjugateTransferStep : Prop := BaseIngredients → UltraproductPolynomialTransfer → UltraproductTranscendenceTransfer → UltraproductAlgebraicInCompositum → PlanePresentationTranscendence → TwoElementRelation →
  UltraproductGeneratorsTransfer
def EllipseInputStep : Prop := BaseIngredients → InfiniteTranscendentalConjugates
def QuadraticEllipseStep : Prop := BaseIngredients → TranscendentalEmbeddingExtension
def MainImplication2 : Prop := BaseIngredients → PlanePresentationTranscendence → InfiniteTranscendentalConjugates → TranscendentalEmbeddingExtension → DirectionalRigidity
def CommonDenominatorStep : Prop := BaseIngredients → CommonDenominatorBound2
def integralSpecStep : Prop := BaseIngredients → PolynomialRootHeightBound5
def SpecializedRootHeightBoundOfRootBound : Prop := BaseIngredients → PolynomialRootHeightBound5 → SpecializedRootHeightBound2
def SpecializationHeightStep : Prop := BaseIngredients → UltraproductExistsAndFunctorial → UltraproductPolynomialTransfer → UltraproductGeneratorsTransfer → DirectionalRigidity → CommonDenominatorBound2 → SpecializedRootHeightBound2 →
  SpecializationHeightBound5
def SectionHeightInputStep : Prop := BaseIngredients → StandardGradedFiltrationsExist
def UltraproductBoundStep : Prop := BaseIngredients → UltraproductValuationRingOfFiltrations
def BoundedSetArithmeticStep : Prop := BaseIngredients → GradedFiltrationLinearBounds
def BoxEstimateStep : Prop := BaseIngredients → EmbeddingFiberIntegralBound
def BoxCountingStep : Prop := BaseIngredients → InverseSquareDiskIntegralBound
def BoxCombinationStep : Prop := BaseIngredients → EmbeddingFiberIntegralBound → InverseSquareDiskIntegralBound → EmbeddingMassProductBound
def DegreeHeightStep2 : Prop := BaseIngredients → LocalLogarithmicFormCriterion
def FrameHeightStep : Prop := BaseIngredients → FrameHeightBounds
def LocalRingStep : Prop := BaseIngredients → LocalRingProperties
def sectionLawsStep : Prop := BaseIngredients → SectionEvaluationProperties
def PointEvaluationOfLocalRingProperties : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties
def ProjectiveEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → ProjectiveEvaluationCriterion
def UltrafilterPointStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → UltrafilterPointExistence
def CoefficientSizeTransferStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → ValuationSpecializationProperties
def ProperCoverBoundStep : Prop := BaseIngredients → LocalRingProperties → UltraproductExistsAndFunctorial → UltraproductValuationRingOfFiltrations → UltrafilterPointExistence → ValuationSpecializationProperties → UniformProperCoverBounds
def FiberCoverInputStep : Prop := BaseIngredients → LocalRingProperties → RegularOnInfPullbackDecomposition
def FiberCoverBoundStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → GradedFiltrationLinearBounds → UniformProperCoverBounds → RegularOnInfPullbackDecomposition → UniformFiberCoverBounds
def UniformizerRestrictionStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty
def PointEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → CurvePointEvaluationProperties
def DedekindRegularStep : Prop := BaseIngredients → AffineRegularFunctionsDedekind
def ParameterDifferentialStep : Prop := BaseIngredients → ParameterDifferentialProperties
def GeometricIntegralityStep : Prop := BaseIngredients → StandardSmoothCurveLocalDomain → SmoothConnectedGeometricallyIntegral
def PlanePresentationStep : Prop := BaseIngredients → PlanePresentationBaseChange
def DepthScalingStep : Prop := BaseIngredients → CurvePointEvaluationProperties → InfiniteDepthScaling
def SectionHeightStep : Prop := BaseIngredients → StandardGradedFiltrationsExist → EmbeddingMassProductBound → LocalLogarithmicFormCriterion → FrameHeightBounds → ParameterDifferentialProperties → InfiniteDepthScaling → HeightBoundOfSectionData
def CanonicalSemiampleStep : Prop := BaseIngredients → PositiveGenusCanonicalSemiample
def CanonicalChartStep : Prop := BaseIngredients → StandardSmoothDualisingDerivation → LocalRingProperties → CanonicalChartExistence
def AlmostSuperadditiveStep : Prop := BaseIngredients → LocalRingProperties → NodalLocalWeightProperties
def SmoothLocusStep : Prop := BaseIngredients → LocalRingProperties → NodalLocalWeightProperties → SmoothLocusProperties
def AtlasStep : Prop := BaseIngredients → JacobianIdealSelfGenerated → SmoothLocusProperties → FiniteChartCover
def AffineFiberEvaluationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → SectionEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → AffineFiberEvaluationProperties
def SmoothFiberMembershipStep : Prop := BaseIngredients → IndependentDerivationsAtDualisingZero → DerivationDependence → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → AffineRegularFunctionsDedekind → SmoothLocusProperties →
  AffineFiberEvaluationProperties → SmoothFiberLocusMembership
def BoundedRepresentationStep : Prop := BaseIngredients → BoundedLinearSystemSolution → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → NodalLocalWeightProperties → SmoothLocusProperties → AffineFiberEvaluationProperties →
  SmoothFiberLocusMembership → ExistsFormOnSmoothFibers
def WeightedReductionStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → NodalLocalWeightProperties → AffineFiberEvaluationProperties → SmoothFiberLocusMembership
  → LocalDifferentialGeneration
def FiberSpecializationStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → RestrictionProperty → CurvePointEvaluationProperties → ParameterDifferentialProperties → NodalLocalWeightProperties →
  ExistsFormOnSmoothFibers → LocalDifferentialGeneration → FiberSectionSpecialization
def SmoothRestrictionStep : Prop := BaseIngredients → SmoothLocusOfJacobianDerivation → SmoothLocusProperties → SmoothRestrictionOfSmoothFibers
def SmoothFiberExistenceStep : Prop := BaseIngredients → SmoothConnectedGeometricallyIntegral → SmoothLocusProperties → SmoothRestrictionOfSmoothFibers → SmoothFiberExistence
def FunctionFieldUniquenessStep : Prop := BaseIngredients → SectionEvaluationProperties → RestrictionProperty → AffineRegularFunctionsDedekind → AffineFiberEvaluationProperties → FiberFunctionFieldUniqueness
def ChartRigidityStep : Prop := BaseIngredients → SectionEvaluationProperties → SmoothFiberExistence → FiberFunctionFieldUniqueness → ChartRigidityOfFiniteModuli
def RestrictedPolynomialStep : Prop := BaseIngredients → LocalRingProperties → RelativeSemiampleFiniteCover
def PresentationRatioStep : Prop := BaseIngredients → LocalRingProperties → LocalPresentationRatioRegularity
def ImageScalingStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → PresentationImageScaling
def UniformChartScaleStep : Prop := BaseIngredients → JacobianFiberDegreeBound → SpecializationHeightBound5 → GradedFiltrationLinearBounds → PointEvaluationProperties → SectionEvaluationProperties → NodalLocalWeightProperties →
  AffineFiberEvaluationProperties → SmoothFiberLocusMembership → ChartRigidityOfFiniteModuli → UniformChartScaleBounds
def UniformSectionDataStep : Prop := BaseIngredients → LocalRingProperties → PointEvaluationProperties → UniformFiberCoverBounds → RestrictionProperty → CurvePointEvaluationProperties → NodalLocalWeightProperties → FiniteChartCover →
  FiberSectionSpecialization → RelativeSemiampleFiniteCover → LocalPresentationRatioRegularity → PresentationImageScaling → UniformChartScaleBounds → UniformSectionDataOfFiniteModuli
def FamilyRealizationStep : Prop := BaseIngredients → PositiveGenusCanonicalSemiample → CanonicalChartExistence → NodalLocalWeightProperties → RelativeSemiampleFiniteCover → PositiveGenusFamilyRealization
def FamilyHeightStep : Prop := BaseIngredients → PlanePresentationBaseChange → HeightBoundOfSectionData → UniformSectionDataOfFiniteModuli → FamilyHeightOfCanonicalAndPlaneBounds

structure AuxiliaryParameterEstimates : Prop where
  base_change2 : PresentationDerivationStep
  reduction_good : DerivationUniquenessStep
  kernel_finite : DerivationSpanStep
  torsion_injective : DerivationKernelStep
  tangent_space : JacobianDerivationStep
  formal_group : DualisingDerivationIdentityOfGeometry
  torsion_bound : CotangentStep
  tangent_torsion : TangentStep
  height_lower : SmoothnessCriterionStep
  height_upper : PlaneCurveChartStep
  canonical_height : AtlasCoverStep
  descent_map : NodeIdentitiesStep
  selmer_bound : DeterminantBoundStep2
  rank_bound : CramerQuotientChainStep
  lattice_covolume : IrreducibilityInputStep
  lattice_minimum : UltraproductFieldStep
  gap_principle : UltraproductPolynomialStep
  repulsion : UltraproductAlgebraicStep
  large_points_gap : UltraproductTranscendenceStep
  small_points : UltraproductDegreeStep
  counting_large : UltraproductFieldDegreeStep
  counting_small : TwoGeneratorTranscendenceStep
  sphere_packing : minimalVectorStep
  cone_bound : ConjugateTransferStep
  angle_bound : EllipseInputStep
  total_count : QuadraticEllipseStep
  final_bound : MainImplication2
  clearS : CommonDenominatorStep
  coeff_height_bound : integralSpecStep
  root_height_le_log : SpecializedRootHeightBoundOfRootBound
  discriminant_bound : SpecializationHeightStep
  resultant_bound : SectionHeightInputStep
  norm_bound : UltraproductBoundStep
  liouville_bound : BoundedSetArithmeticStep
  siegel_lemma : BoxEstimateStep
  aux_polynomial : BoxCountingStep
  vanishing_order : BoxCombinationStep
  zero_estimate : DegreeHeightStep2
  extrapolation2 : FrameHeightStep
  interpolation2 : LocalRingStep
  box_estimate2 : sectionLawsStep
  point_evaluation_fiber : PointEvaluationOfLocalRingProperties
  fiber_count : ProjectiveEvaluationStep
  specialization3 : UltrafilterPointStep
  transformed_size : CoefficientSizeTransferStep
  size_monotone : ProperCoverBoundStep
  cube_input : FiberCoverInputStep
  grid_bound : FiberCoverBoundStep
  column_bound : UniformizerRestrictionStep
  gram_det : PointEvaluationStep
  nondegenerate_pair : DedekindRegularStep
  isometry_mod_four : ParameterDifferentialStep
  lp_isometry : GeometricIntegralityStep
  hermitian_pairing : PlanePresentationStep
  theta_transport : DepthScalingStep
  unipotent_preserves : SectionHeightStep
  coset_reduction : CanonicalSemiampleStep
  frame_solution : CanonicalChartStep
  valuation_ring : AlmostSuperadditiveStep
  open_chart : SmoothLocusStep
  noetherian2 : AtlasStep
  sign_condition : AffineFiberEvaluationStep
  weight_simplex : SmoothFiberMembershipStep
  cut_weight : BoundedRepresentationStep
  block_compat : WeightedReductionStep
  exceptional_bound : FiberSpecializationStep
  graded_family : SmoothRestrictionStep
  trailing_coeff : SmoothFiberExistenceStep
  descent_step : FunctionFieldUniquenessStep
  descent_base : ChartRigidityStep
  first_counting_condition2 : RestrictedPolynomialStep
  second_counting_condition2 : PresentationRatioStep
  counting_total : ImageScalingStep
  tail_bound : UniformChartScaleStep
  growth_bound2 : UniformSectionDataStep
  closing_bound : FamilyRealizationStep
  main_theorem2 : FamilyHeightStep

structure ExplicitBoundsAndTwoVarietyInputs : Prop where
  heightInput5 : FamilyHeightOfCanonicalAndPlaneBounds
  heightResults : ProjectiveEvaluationCriterion
  nodeInput : JacobianDerivationExistenceAndSpan
  node_identities : NodeIdentities2
  finalInput2 : PositiveGenusFamilyRealization

theorem AuxiliaryParameterEstimates.top (s : AuxiliaryParameterEstimates) (b : BaseIngredients) : ExplicitBoundsAndTwoVarietyInputs :=
  have hCopyData := s.base_change2 b
  have hCopyWeights := s.reduction_good b
  have hCopyRelations := s.kernel_finite b
  have hCopyBounds := s.torsion_injective b
  have hCopyFamily := s.tangent_space b hCopyData hCopyWeights hCopyRelations hCopyBounds
  have hLinearData := s.formal_group b
  have rank' := s.torsion_bound b
  have hTangent := s.tangent_torsion b
  have hTangent2 := s.height_lower b
  have hTangentCoordinates := s.height_upper b hCopyData
  have hPlaneChart := s.canonical_height b
  have hLocalGenerators := s.descent_map b hCopyData
  have hNodeIdentities := s.selmer_bound b
  have hNodeCoordinates := s.rank_bound b hLinearData hNodeIdentities
  have hCoordinateOrder := s.lattice_covolume b
  have hCoordinateBounds2 := s.lattice_minimum b
  have hExtensionData2 := s.gap_principle b
  have hGrowthTransfer2 := s.repulsion b
  have hExtensionBounds := s.large_points_gap b
  have hTranscendence := s.small_points b
  have hGeneratorRelations := s.counting_large b hGrowthTransfer2 hExtensionBounds hTranscendence
  have hVectorProperties := s.counting_small b
  have relation' := s.sphere_packing b
  have hMatrixEstimate2 := s.cone_bound b hExtensionData2 hExtensionBounds hGeneratorRelations hVectorProperties relation'
  have hMinimalConjugates := s.angle_bound b
  have embed' := s.total_count b
  have hEmbeddingBounds := s.final_bound b hVectorProperties hMinimalConjugates embed'
  have hClearDenominators4 := s.clearS b
  have hImplicitPolynomial := s.coeff_height_bound b
  have hImplicitHeight := s.root_height_le_log b hImplicitPolynomial
  have hHeightComparison4 := s.discriminant_bound b hCoordinateBounds2 hExtensionData2 hMatrixEstimate2 hEmbeddingBounds hClearDenominators4 hImplicitHeight
  have hWeightProperties := s.resultant_bound b
  have hUniformBound15 := s.norm_bound b
  have hLocalEstimates3 := s.liouville_bound b
  have hWeightEstimates2 := s.siegel_lemma b
  have hGrowthEstimate7 := s.aux_polynomial b
  have hProductBound28 := s.vanishing_order b hWeightEstimates2 hGrowthEstimate7
  have hSumBound29 := s.zero_estimate b
  have compare' := s.extrapolation2 b
  have hLocalEquation := s.interpolation2 b
  have hPlaceResidue := s.box_estimate2 b
  have hLiftResidue2 := s.point_evaluation_fiber b hLocalEquation
  have hLinearRelation := s.fiber_count b hLocalEquation hLiftResidue2
  have hCoefficientChoice := s.specialization3 b hLocalEquation hLiftResidue2 hPlaceResidue
  have hCoefficientTransfer := s.transformed_size b hLocalEquation hLiftResidue2 hPlaceResidue
  have hCoefficientBounds := s.size_monotone b hLocalEquation hCoordinateBounds2 hUniformBound15 hCoefficientChoice hCoefficientTransfer
  have product' := s.cube_input b hLocalEquation
  have hFamilyEstimate5 := s.grid_bound b hLocalEquation hLiftResidue2 hPlaceResidue hLocalEstimates3 hCoefficientBounds product'
  have restrict' := s.column_bound b hLocalEquation hLiftResidue2
  have hUniformFamilyBound := s.gram_det b hLocalEquation hLiftResidue2
  have hBaseData8 := s.nondegenerate_pair b
  have hScaleData3 := s.isometry_mod_four b
  have hComparisonInput4 := s.lp_isometry b hCoordinateOrder
  have hInitialBound6 := s.hermitian_pairing b
  have scale_same_index := s.theta_transport b hUniformFamilyBound
  have hScaleComparison4 := s.unipotent_preserves b hWeightProperties hProductBound28 hSumBound29 compare' hScaleData3 scale_same_index
  have hLocalData10 := s.coset_reduction b
  have hLocalComparison2 := s.frame_solution b hTangentCoordinates hLocalEquation
  have hChartData2 := s.valuation_ring b hLocalEquation
  have hChartCover := s.open_chart b hLocalEquation hChartData2
  have atlas' := s.noetherian2 b hPlaneChart hChartCover
  have hRestrictionData := s.sign_condition b hLocalEquation hLiftResidue2 hPlaceResidue restrict' hUniformFamilyBound
  have hRankRestriction := s.weight_simplex b rank' hTangent hLocalEquation hLiftResidue2 restrict' hBaseData8 hChartCover
    hRestrictionData
  have hCoverRestriction := s.cut_weight b hLinearData hLocalEquation hLiftResidue2 restrict' hChartData2 hChartCover hRestrictionData
    hRankRestriction
  have hRestrictedRankBound := s.block_compat b hLocalEquation hLiftResidue2 restrict' hUniformFamilyBound hChartData2 hRestrictionData hRankRestriction
  have hRestrictedScale := s.exceptional_bound b hLocalEquation hLiftResidue2 restrict' hUniformFamilyBound hScaleData3 hChartData2
    hCoverRestriction hRestrictedRankBound
  have hCoverComparison := s.graded_family b hTangent2 hChartCover
  have hChartComparison3 := s.trailing_coeff b hComparisonInput4 hChartCover hCoverComparison
  have hBaseRestriction := s.descent_step b hPlaceResidue restrict' hBaseData8 hRestrictionData
  have hComparisonResult := s.descent_base b hPlaceResidue hChartComparison3 hBaseRestriction
  have hLocalBound20 := s.first_counting_condition2 b hLocalEquation
  have hLocalAux15 := s.second_counting_condition2 b hLocalEquation
  have hJointData := s.counting_total b hLocalEquation hLiftResidue2
  have hChartRestriction := s.tail_bound b hNodeCoordinates hHeightComparison4 hLocalEstimates3 hLiftResidue2 hPlaceResidue hChartData2 hRestrictionData
    hRankRestriction hComparisonResult
  have hAtlasRestriction := s.growth_bound2 b hLocalEquation hLiftResidue2 hFamilyEstimate5 restrict' hUniformFamilyBound hChartData2 atlas'
    hRestrictedScale hLocalBound20 hLocalAux15 hJointData hChartRestriction
  have hLocalConclusion := s.closing_bound b hLocalData10 hLocalComparison2 hChartData2 hLocalBound20
  have hComparisonConclusion := s.main_theorem2 b hInitialBound6 hScaleComparison4 hAtlasRestriction
  ⟨hComparisonConclusion, hLinearRelation, hCopyFamily, hLocalGenerators, hLocalConclusion⟩

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
