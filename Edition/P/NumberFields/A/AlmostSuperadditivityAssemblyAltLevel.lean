/- Reading edition
Assembly variant combining arithmetic, extension, box, counting, basis and presentation
estimates with an alternative level hypothesis and bundled slope inputs to derive the
almost superadditive statement.
-/

import P.NumberFields.P.PrimePowerLiftsToFrobeniusData
import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.Arithmetic.S.StageDimensionAndScaleBounds

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

theorem combine_scaling_components (chainLaws : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : PrimeSelectionExists)
    (localShiftPoint : ChainContractionConclusion) (top : TowerEstimate)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound)
    (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A n ι _ _ K dep τ hK sh hShape M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK.num sh R hShape M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := chainLaws K dep τ hK.num sh
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep ∘ base_proof K dep τ, fun l => m * scaledCeiling K τ l, mv, hq.le,
    ((A.bracket2 q).center_properties _ 0).2.1, R.hFrameFixed2, fun α => ⟨(r.kind.2 α ▸ (r.size (base_proof K dep τ α)).1 :),
        (r.size _).2⟩, hEntrywise, hMvSpec, fun z hz => (off z hz).2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq,
        auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ =>
        ⟨R.towerSpan q m ω, ((A.bracket2 q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shearMatrix K dep τ hK.num sh R q m hq ω z _ supp (off z fun l I => (hz l I).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))).1⟩⟩

structure SlopeAndTransferHypotheses : Prop where
  inputAux : ModelBoundsFromWittCounts
  baseBound10 : LogHouseAndNormEstimates
  transfer : SlopeEstimateImplication
  modelSetup : BlockGramDistanceBounds
  modelPointGeometry : ModelPointGeometryReduction
  frameApproximation2 : RepresentationTransportReduction
  slopeBase : CoordinateShiftProfileReduction
  slopeAux : ScaledSumProfileReduction
  localShift : CommonPrimeTransferReduction
  geometryStep : RepresentationDistanceReduction
  genericFiberReduction : BoundedIntegerReduction
  intermediateOrder : RowShearReduction
  transferStep4 : ModularInputReduction
  displacement : EquivariantRenamingReduction
  level_step_of_indep_and_displacement : LevelStepLiftingReduction2
  transferAux : IteratedLevelLiftingReduction
  midpoint : CenteredDistanceComparisonReduction
  slopeEstimate2 : DirectSumRepresentationReduction
  baseInput12 : ConeHalvingDistanceBound
  preliminaryHeights : RecursiveScaleBounds
  intervalModel2 : ModelExistenceFromWittCounts

theorem main_of_inputs3 (arith : ∃ A : ArithmeticModel, FrobeniusInvariantImageDimension A) (extend : jetExtensionStatement)
    (additionLawsExistIff : allDataBoxEstimates) (hCountingInput : WittHomCountBounds)
    (number_field_house_bound : boundedIntegralBasisExistence) (growth_input2 : weightedPresentationStatement)
    (level : frobeniusDataWithAuxiliaryEstimates) (bounded_slope_input : SlopeAndTransferHypotheses)
    (st : AuxiliaryParameterEstimates) : LatticeRealizationOfStageHypotheses := by
  have inputAux : ForMostGoodPrimesLawsHold := bounded_slope_input.inputAux hCountingInput
  have baseBound10 : LogNormAndHouseBounds := bounded_slope_input.baseBound10
  have transfer : HeightTransfer2 := bounded_slope_input.transfer inputAux
  have modelSetup : WeightedBoundEstimates := bounded_slope_input.modelSetup
  have modelPointGeometry : ModelPointGeometry := bounded_slope_input.modelPointGeometry
  have frameApproximation2 : FrameApproximationLawsHold := bounded_slope_input.frameApproximation2
  have slopeBase : CoordinateShiftProfileEstimates := bounded_slope_input.slopeBase
  have slopeAux : ScaledSumProfileEstimates := bounded_slope_input.slopeAux
  have localShift : WeightedPairingAndNormEstimates := bounded_slope_input.localShift inputAux transfer modelPointGeometry
  have geometryStep : RepresentationDistanceTransfer := bounded_slope_input.geometryStep inputAux transfer modelPointGeometry frameApproximation2
  have genericFiberReduction : GenericFiberReductionEstimate := bounded_slope_input.genericFiberReduction inputAux baseBound10
  have intermediateOrder : RowShearEstimates := bounded_slope_input.intermediateOrder inputAux modelPointGeometry genericFiberReduction
  have transferStep4 : NearFixedApproxLawsHold := bounded_slope_input.transferStep4 inputAux transfer modelPointGeometry
  have displacement : EquivariantRenamingTransfer := bounded_slope_input.displacement
  have level_step_of_indep_and_displacement : LevelStepLifting2 := bounded_slope_input.level_step_of_indep_and_displacement inputAux transfer displacement
  have transferAux : IteratedLevelLifting := bounded_slope_input.transferAux transfer level_step_of_indep_and_displacement
  have midpoint : BusemannDistance := bounded_slope_input.midpoint
  have slopeEstimate2 : localApproxSumStatement := bounded_slope_input.slopeEstimate2 modelPointGeometry frameApproximation2
  have baseInput12 : midpointContractionStatement := bounded_slope_input.baseInput12
  have preliminaryHeights : preliminaryHeightsStatement := bounded_slope_input.preliminaryHeights
  have intervalModel2 : IntervalModelExistenceOverFrobenius := bounded_slope_input.intervalModel2 hCountingInput
  have finish : RepresentationTransfer := st.finish inputAux modelSetup modelPointGeometry frameApproximation2
  have slopeChain : BasicLiftProperties := st.slopeChain inputAux modelPointGeometry frameApproximation2 slopeBase finish
  have hTransferFinish : ScaleAssembly := st.hTransferFinish inputAux transfer slopeBase slopeEstimate2 finish
  have hPrelimFinish : AveragedLift := st.hPrelimFinish inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase genericFiberReduction
      baseInput12 finish
  have finalStep2 : LiftDistance := st.finalStep2 inputAux modelSetup modelPointGeometry frameApproximation2 slopeBase
      geometryStep finish
  have stepFinish : ScaledSumLift := st.stepFinish inputAux frameApproximation2 slopeBase slopeAux finish
  have stepEstimate3 : SpanningBasisExists := st.stepEstimate3 number_field_house_bound
  have stepLimit : LevelWeightNormAndMassLaws := st.stepLimit
  have exponentStep : OrderRespectingMatrixInvariance := st.exponentStep stepLimit
  have swapAt : UnitScaleAndSwapInvariance := st.swapAt modelPointGeometry stepLimit
  have tensorBound2 : ShearedFiltrationGeometryHolds := st.tensorBound2 modelPointGeometry stepLimit
  have stepAux : BoundedBlockShear := st.stepAux slopeBase
  have hIntermediateOrder : ShiftedInterpolationLift := st.hIntermediateOrder inputAux intermediateOrder stepLimit
  have hOrderTransfer : TransferBound := st.hOrderTransfer inputAux baseBound10 frameApproximation2 slopeBase localShift modelSetup
      swapAt hIntermediateOrder
  have hStageBase : AveragedHeightBound := st.hStageBase
  have slopeTransferStep : CutParameterBounds := st.slopeTransferStep inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase
      localShift
    modelSetup baseInput12 finish stepLimit tensorBound2 hIntermediateOrder hOrderTransfer hStageBase
  have slopePrelim : LiftParameterBounds := st.slopePrelim inputAux baseBound10 frameApproximation2 slopeBase localShift
      modelSetup finish
    stepLimit swapAt hIntermediateOrder hOrderTransfer hStageBase
  have hOrderFinish2 : BasicOrderLiftProperties := st.hOrderFinish2 inputAux frameApproximation2 slopeBase finish slopeChain hTransferFinish
      stepLimit exponentStep
  have chainStep3 : DecrementOrderLift := st.chainStep3 baseBound10 slopeChain finalStep2 stepLimit stepAux
      slopePrelim hOrderFinish2
  have finishStep : SingleCoordHalvingStep := st.finishStep slopeChain hTransferFinish hPrelimFinish finalStep2 stepFinish
  have pairedProcess : IteratedSingleCoordLift := st.pairedProcess slopeChain finishStep
  have pairStep2 : SubsetMonomialOrderLift := st.pairStep2 slopeChain stepLimit stepAux slopeTransferStep hOrderFinish2
  have hOrderConclusion : MonomialRowOrderLift := st.hOrderConclusion pairStep2 chainStep3 hOrderFinish2
  have filtrationLaws : BoundedCoeffRowOrderLift := st.filtrationLaws baseBound10 stepLimit stepAux slopePrelim chainStep3
      hOrderConclusion
    hOrderFinish2
  have bounded_filtration_laws : ValueContextBounds := st.bounded_filtration_laws transfer
  have firstConsequence : ValueRepresentation := st.firstConsequence inputAux transfer modelPointGeometry frameApproximation2 transferStep4 bounded_filtration_laws
  have representationInput : ShearFrameLaws := st.representationInput
  have pairedRep : PairedRepresentation := st.pairedRep inputAux modelPointGeometry firstConsequence representationInput
  have stepConsequence : pairedWeightShearInvariance := st.stepConsequence firstConsequence representationInput
  have slopeControlStep : ProfileRenaming := st.slopeControlStep slopeBase
  have secondConsequence : representationMetricEstimates := st.secondConsequence inputAux modelSetup frameApproximation2 localShift bounded_filtration_laws
  have extraInput : singleStepContractionLaws := st.extraInput
  have expansionInput2 : hasBoundedWittRepresentatives := st.expansionInput2 inputAux modelPointGeometry frameApproximation2 geometryStep representationInput
  have slopeStep : ArithmeticShearEstimate := st.slopeStep inputAux baseBound10 frameApproximation2 intermediateOrder
  have combinedConsequence : IntegralRepresentation := st.combinedConsequence inputAux baseBound10 firstConsequence representationInput slopeControlStep secondConsequence slopeStep
  have filtrationStep2 : DisjointScaleTransfer := st.filtrationStep2 inputAux transfer frameApproximation2 slopeEstimate2 bounded_filtration_laws
  have replicate2 : DisjointCopySystem := st.replicate2 bounded_filtration_laws firstConsequence slopeControlStep secondConsequence filtrationStep2
  have upperBound : upperLengthBound := st.upperBound
  have towerBound5 : localLiouvilleInequality := st.towerBound5
  have initialInput : layeredChainIndexLaws := st.initialInput
  have initialAux : layeredChainShearLaws := st.initialAux initialInput
  have hInitialConsequence : layeredWeightEstimates := st.hInitialConsequence modelSetup initialInput
  have initialStep : supportedWeightExtensionBound := st.initialStep modelSetup initialInput hInitialConsequence
  have initialFirstConsequence : boundedProductExpansionExistence := st.initialFirstConsequence initialInput expansionInput2 pairedRep replicate2
  have uniform_integral_group_laws : PrimeSelectionExists := st.uniform_integral_group_laws inputAux transfer initialInput bounded_filtration_laws combinedConsequence
  have initialExtraConsequence : LayeredContractionConclusion := st.initialExtraConsequence initialInput extraInput
  have hLocalShift : ChainContractionConclusion := st.hLocalShift initialInput hInitialConsequence firstConsequence slopeControlStep secondConsequence
      extraInput initialExtraConsequence
  have stage_reduction : RenamedShearBound := st.stage_reduction inputAux initialInput initialAux slopeControlStep
  have midpointBound : FrobeniusValueBound := st.midpointBound midpoint hInitialConsequence
  have secondaryConsequence : TowerHeightBound2 := st.secondaryConsequence hLocalShift midpointBound
  have hTop11 : TowerEstimate := st.hTop11 transferStep4 transferAux bounded_filtration_laws hLocalShift stage_reduction
      secondaryConsequence
  have combinedInitialStep : expansionWeightedLowerBound := st.combinedInitialStep initialInput hInitialConsequence initialStep pairedRep slopeControlStep secondConsequence
  have secondarySideConsequence : smallShearDisplacementExistence := st.secondarySideConsequence initialInput initialAux slopeControlStep hLocalShift
  have combinedInitialConsequence : towerPointComparisonBounds := st.combinedInitialConsequence initialInput hInitialConsequence firstConsequence slopeControlStep secondConsequence
  have combinedStepConsequence : towerPointShearDisplacementBound := st.combinedStepConsequence initialInput firstConsequence representationInput slopeControlStep secondConsequence
  have initialSideConsequence : exponentBoundsAndShearRenamings := st.initialSideConsequence initialInput initialAux slopeControlStep
  have auxiliaryStep : reductionStabilizerLaws := st.auxiliaryStep modelPointGeometry representationInput
  have hWeightedDegree2 : weightedDegreeLowerBound := st.hWeightedDegree2 transferStep4 initialInput hInitialConsequence bounded_filtration_laws firstConsequence
      slopeControlStep secondConsequence
  have firstStepConsequence : existsStepWithValueLowerBound := st.firstStepConsequence transferStep4 bounded_filtration_laws firstConsequence
  have hFrameEvaluation : frameEvaluationExistence := st.hFrameEvaluation initialInput hInitialConsequence expansionInput2 firstConsequence slopeControlStep secondConsequence bounded_filtration_laws
      firstStepConsequence
  have linkedConsequence : scaledStepReductionEstimate := st.linkedConsequence inputAux modelPointGeometry frameApproximation2 bounded_filtration_laws
  have jointInput : reductionApproximationLatticeLaws := st.jointInput inputAux
  have initialJointConsequence : LocalApproximationLatticeLaws := st.initialJointConsequence inputAux initialInput slopeControlStep jointInput
  have linkedStepConsequence : frameEvaluationReductionEstimates := st.linkedStepConsequence firstConsequence representationInput stepConsequence linkedConsequence jointInput
  have jointConclusion : RenamingControl := st.jointConclusion inputAux auxiliaryStep initialJointConsequence linkedStepConsequence
  have upperBoundConsequence : expressionValueGramUpperBound := st.upperBoundConsequence transferStep4 bounded_filtration_laws firstConsequence jointConclusion upperBound
  have corner : RectangleThreshold := st.corner modelSetup initialInput firstConsequence representationInput slopeControlStep secondConsequence
  have independentConsequence : BoundedExpressionReduction := st.independentConsequence transferStep4 bounded_filtration_laws representationInput jointConclusion
  have jointStepConsequence : stageValueLowerBound := st.jointStepConsequence representationInput initialJointConsequence linkedStepConsequence
  have congruence : UniformityBounds := st.congruence baseBound10 bounded_filtration_laws firstConsequence representationInput stepConsequence slopeStep
      hWeightedDegree2
    linkedConsequence initialJointConsequence linkedStepConsequence
  have liouville : Liouville := st.liouville initialInput firstConsequence representationInput stepConsequence slopeControlStep secondConsequence
      towerBound5
    jointConclusion upperBoundConsequence corner
  have reduction : FrobeniusPointReduction := st.reduction inputAux baseBound10 initialInput slopeControlStep initialJointConsequence
      linkedStepConsequence
  have first_ingredient : ExpressionAtomBound := st.first_ingredient
  have second_ingredient : EvaluationInput := st.second_ingredient
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence baseBound10 first_ingredient
  have hPairedProcess : ScaledShearNondegeneracyAndTranslation := st.hPairedProcess representationInput
  have hPrimeFrame : primeFrameExistenceAvoidingDivisors := combine_scaling_components initialInput initialFirstConsequence uniform_integral_group_laws hLocalShift
      hTop11 combinedInitialStep
    secondarySideConsequence combinedInitialConsequence combinedStepConsequence initialSideConsequence
  have hCombinedIngredients : BoundedSlopeConclusion := st.hCombinedIngredients first_ingredient second_ingredient hPairedProcess hPrimeFrame
      hFrameEvaluation
    independentConsequence jointStepConsequence congruence liouville reduction pairedConsequence
  have chartBounds : AuxiliaryParameterExistence := st.chartBounds
  have chartSize : AuxiliarySizeBounds := st.chartSize preliminaryHeights
  have stepOne : FrameReductionEstimates := st.stepOne
  have presentation2 : LiftContextBounds := st.presentation2 stepOne
  have auxSizes : BaseAtAuxiliarySizes := st.auxSizes hCountingInput chartSize stepOne
  have liftCondition : PresentationLiftCondition := st.liftCondition stepOne presentation2 auxSizes pairedProcess
  have hPullbackInput : FrameValueContextBounds := st.hPullbackInput baseBound10 stepOne
  have hStepConclusion3 : FrameRepresentationConditions := st.hStepConclusion3 inputAux baseBound10 frameApproximation2 slopeChain filtrationLaws stepOne
      presentation2
    auxSizes liftCondition
  intro F _ _ T s m J hyp one hPar
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := degreeTheory_nonempty A₀
  obtain ⟨B, dg, hBExt⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.InfiniteDepthScaling.stageHypotheses_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := chartBounds F T.n m J n0 nm hPar
  obtain ⟨G⟩ := growth_input2 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := stepEstimate3 F
  obtain ⟨s₁, s₂⟩ := chartSize F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, hS0Spec, sizes, -, ξ, cont⟩ :=
      level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : LocalExpansionData := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, hSSpec⟩ := intervalModel2 (A := A) S₀ ξ (additionLawsExistIff A) (S₀.kappa_nonneg3.trans num.ackermannBound2.2.1) cont
  have pre : FrameReduction (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω :=
      ⟨par, num, hS0Spec, hSSpec, sizes, hBExt⟩
  exact hCombinedIngredients (A := A) T (frameValueContext S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨hPullbackInput pre, (hStepConclusion3 pre).1, (hStepConclusion3 pre).2⟩ hyp one rfl tol

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
