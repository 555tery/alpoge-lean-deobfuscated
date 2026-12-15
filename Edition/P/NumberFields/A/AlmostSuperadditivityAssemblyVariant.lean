/- Reading edition
Variant assembly that combines arithmetic, extension, counting, presentation, level and
several auxiliary inputs with a smaller bundle of slope hypotheses to prove the almost
superadditive statement.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Arithmetic.L.LiftedConstraintsFromScalingModel

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 coordinateShear2 SeparatedByPoints)

theorem combine_scaling_components (chainLaws : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : ExistsGrowthPrimeAvoidingDivisor) (localShiftPoint : ForwardChainAndDisplacementOfGrowth) (top : LocalValueUpperBoundOfGrowth)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound) (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A n ι _ _ K dep τ hK sh hShape M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK.num sh R hShape M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := chainLaws K dep τ hK.num sh
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep τ ∘ base_proof K dep τ, fun l => m * slotExponent K τ l, mv, hq.le,
    ((A.bracket2 q).center_properties _ 0).2.1, R.hFrameFixed2, fun α => ⟨(r.kind.2 α ▸ (r.size (base_proof K dep τ α)).1 :), (r.size _).2⟩, hEntrywise, hMvSpec,
    fun z hz => (off z hz).2.2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ => ⟨R.towerSpan q m ω, ((A.bracket2 q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp => ?_⟩⟩
  have two := off z fun l I => (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact shearMatrix K dep τ hK.num sh R q m hq ω z _ (fun l h => h.elim (supp l) (two.1 l)) two.2.1

structure SlopeInputs : Prop where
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
  hBaseTransfer : ModularInputReduction
  midpoint : CenteredDistanceComparisonReduction
  slopeEstimate2 : DirectSumRepresentationReduction
  baseInput12 : ConeHalvingDistanceBound
  preliminaryHeights : RecursiveScaleBounds
  intervalModel2 : ModelExistenceFromWittCounts

theorem main_of_inputs2 (arith : ∃ A : ArithmeticModel, FrobeniusInvariantImageDimension A) (extend : jetExtensionStatement) (additionLawsExistIff : allDataBoxEstimates) (baseInput11 : WittHomCountBounds)
    (constant_taylor_jet_closure : ConstantTaylorJetClosure) (hHouseAux : DifferentPowerGivesConstantJet) (divisible_trace_dual_frame_exists : divisibleTraceDualFrameExistence) (reduced_basis_exists : LatticeBasisAndCoordinateBounds)
    (hWeighted9 : weightedPresentationStatement) (level : frobeniusDataWithWittEstimates) (bounded_slope_input : SlopeInputs)
    (st : AuxiliaryParameterEstimates) : MainStatement4 := by
  have inputAux : ForMostGoodPrimesLawsHold := bounded_slope_input.inputAux baseInput11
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
  have hBaseTransfer : NearFixedApproxLawsHold := bounded_slope_input.hBaseTransfer inputAux transfer modelPointGeometry
  have hTransfer : IteratedLiftingWithRetainedIndices :=
    st.comparisonProperty2 transfer (st.transferProperty inputAux transfer st.relabel_preserves_independence (st.compatibility4 st.relabel_preserves_independence))
  have midpoint : BusemannDistance := bounded_slope_input.midpoint
  have slopeEstimate2 : localApproxSumStatement := bounded_slope_input.slopeEstimate2 modelPointGeometry frameApproximation2
  have baseInput12 : midpointContractionStatement := bounded_slope_input.baseInput12
  have preliminaryHeights : preliminaryHeightsStatement := bounded_slope_input.preliminaryHeights
  have intervalModel2 : IntervalModelExistenceOverFrobenius := bounded_slope_input.intervalModel2 baseInput11
  have finish : WittRepresentationTransfer := st.finish inputAux modelSetup modelPointGeometry frameApproximation2
  have slopeChain : BasicLiftProperties := st.slopeChain inputAux modelPointGeometry frameApproximation2 slopeBase finish
  have transferStep3 : ScaleAssembly := st.transferStep3 inputAux transfer slopeBase slopeEstimate2 finish
  have intermediate : AdjacentLevelShearLift := st.intermediate inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase genericFiberReduction baseInput12 finish
  have finalStep2 : LiftDistance := st.finalStep2 inputAux modelSetup modelPointGeometry frameApproximation2 slopeBase geometryStep finish
  have hStepFinish : LiftOfScaledSumLift := st.hStepFinish inputAux frameApproximation2 slopeBase slopeAux finish
  have omega_exists : monomialBasisExists := st.omega_exists constant_taylor_jet_closure hHouseAux divisible_trace_dual_frame_exists reduced_basis_exists
  have stepLimit : LevelWeightNormAndMassLaws := st.stepLimit
  have exponentStep : OrderRespectingMatrixInvariance := st.exponentStep stepLimit
  have swapAt : UnitScaleAndSwapInvariance := st.swapAt modelPointGeometry stepLimit
  have tensorBound2 : ShearedFiltrationGeometryHolds := st.tensorBound2 modelPointGeometry stepLimit
  have stepAux : BoundedBlockShear := st.stepAux slopeBase
  have exponentOrderStep : ShiftedInterpolationLift := st.exponentOrderStep inputAux intermediateOrder stepLimit
  have transferBound2 : TransferBound := st.transferBound2 inputAux baseBound10 frameApproximation2 slopeBase localShift modelSetup swapAt exponentOrderStep
  have stepPrelim : AveragedHeightBound := st.stepPrelim
  have slopeTransferStep : CutParameterBounds := st.slopeTransferStep inputAux baseBound10 modelPointGeometry frameApproximation2 slopeBase localShift
    modelSetup baseInput12 finish stepLimit tensorBound2 exponentOrderStep transferBound2 stepPrelim
  have slopePrelim : LiftParameterBounds := st.slopePrelim inputAux baseBound10 frameApproximation2 slopeBase localShift modelSetup finish
    stepLimit swapAt exponentOrderStep transferBound2 stepPrelim
  have orderStep : BasicOrderLiftProperties := st.orderStep inputAux frameApproximation2 slopeBase finish slopeChain transferStep3 stepLimit exponentStep
  have chainStep3 : DecrementOrderLift := st.chainStep3 baseBound10 slopeChain finalStep2 stepLimit stepAux slopePrelim orderStep
  have finishStep : SingleCoordHalvingStep := st.finishStep slopeChain transferStep3 intermediate finalStep2 hStepFinish
  have pairedProcess : IteratedSingleCoordLift := st.pairedProcess slopeChain finishStep
  have pairStep2 : SubsetMonomialOrderLift := st.pairStep2 slopeChain stepLimit stepAux slopeTransferStep orderStep
  have hOrderConclusion : FlagPrimeSelection := st.hOrderConclusion pairStep2 chainStep3 orderStep
  have hFinalOrder : PrimeSelectionAlongChain := st.hFinalOrder constant_taylor_jet_closure baseBound10 stepLimit stepAux slopePrelim chainStep3 hOrderConclusion
    (st.baseProperty chainStep3 orderStep)
    orderStep
  have bounded_filtration_laws : UniversalFiltrationBounds := st.bounded_filtration_laws transfer
  have valueRep : UniversalLocalFactorNetworkLaws := st.valueRep inputAux transfer modelPointGeometry frameApproximation2 hBaseTransfer bounded_filtration_laws
  have representationInput : ShearFrameLaws := st.representationInput
  have pairedRep : LocalFactorNetworkZeroExtension := st.pairedRep inputAux modelPointGeometry valueRep representationInput
  have contractionLaws : pairedWeightShearInvariance := st.contractionLaws valueRep representationInput
  have slopeControlStep : ProfileRenaming := st.slopeControlStep slopeBase
  have orderBound3 : representationMetricEstimates := st.orderBound3 inputAux modelSetup frameApproximation2 localShift bounded_filtration_laws
  have contraction3 : singleStepContractionLaws := st.contraction3
  have expansionInput2 : hasBoundedWittRepresentatives := st.expansionInput2 inputAux modelPointGeometry frameApproximation2 geometryStep representationInput
  have slopeStep : GenericFiberShearLocalFactorNetwork := st.slopeStep inputAux baseBound10 frameApproximation2 intermediateOrder
  have integralRep2 : IntegralRepresentation := st.integralRep2 inputAux baseBound10 valueRep representationInput slopeControlStep orderBound3 slopeStep
  have slope_transfer : DisjointScaleTransfer := st.slope_transfer inputAux transfer modelPointGeometry frameApproximation2 bounded_filtration_laws
  have replicate2 : DisjointCopySystem := st.replicate2 bounded_filtration_laws valueRep slopeControlStep orderBound3 slope_transfer
  have upperBound : upperLengthBound := st.upperBound
  have initialData10 : localLiouvilleInequality := st.initialData10
  have chainIndexLaws : layeredChainIndexLaws := st.chainIndexLaws
  have projection3 : layeredChainShearLaws := st.projection3 chainIndexLaws
  have layeredWeight : layeredWeightEstimates := st.layeredWeight modelSetup chainIndexLaws
  have firstStep : supportedWeightExtensionBound := st.firstStep modelSetup chainIndexLaws layeredWeight
  have productExpansion : boundedProductExpansionExistence := st.productExpansion chainIndexLaws expansionInput2 pairedRep replicate2
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := st.uniform_integral_group_laws inputAux transfer chainIndexLaws bounded_filtration_laws integralRep2
  have layeredContraction : LayeredContractionConclusion := st.layeredContraction chainIndexLaws contraction3
  have chainContraction : ForwardChainAndDisplacementOfGrowth := st.chainContraction chainIndexLaws layeredWeight valueRep slopeControlStep orderBound3 contraction3 layeredContraction
  have degreeBound26 : RenamedShearBound := st.degreeBound26 inputAux st.slope_estimate_of_combined_bounds chainIndexLaws projection3 slopeControlStep
  have midpointBound : LocalPairingBoundOfApproxInvariance := st.midpointBound midpoint layeredWeight
  have towerHeight : NegLocalValueFunctionalBoundsOfGrowth := st.towerHeight chainContraction midpointBound
  have towerEstimate : LocalValueUpperBoundOfGrowth := st.towerEstimate (st.structureProperty inputAux) hTransfer bounded_filtration_laws chainContraction degreeBound26 towerHeight
  have weightedLowerBound : expansionWeightedLowerBound := st.weightedLowerBound chainIndexLaws layeredWeight firstStep pairedRep slopeControlStep orderBound3
  have frameBound : smallShearDisplacementExistence := st.frameBound chainIndexLaws projection3 slopeControlStep chainContraction
  have towerComparison : towerPointComparisonBounds := st.towerComparison chainIndexLaws layeredWeight valueRep slopeControlStep orderBound3
  have shearDisplacement : towerPointShearDisplacementBound := st.shearDisplacement chainIndexLaws valueRep representationInput slopeControlStep orderBound3
  have independence2 : exponentBoundsAndShearRenamings := st.independence2 chainIndexLaws projection3 slopeControlStep
  have stabilizerLaws2 : reductionStabilizerLaws := st.stabilizerLaws2 modelPointGeometry representationInput
  have degreeLower : weightedDegreeLowerBound := st.degreeLower hBaseTransfer chainIndexLaws layeredWeight bounded_filtration_laws valueRep slopeControlStep orderBound3
  have uniformInput : existsStepWithValueLowerBound := st.uniformInput hBaseTransfer bounded_filtration_laws valueRep
  have frameExistence3 : frameEvaluationExistence := st.frameExistence3 chainIndexLaws layeredWeight expansionInput2 valueRep slopeControlStep orderBound3 bounded_filtration_laws uniformInput
  have scaledReduction2 : scaledStepReductionEstimate := st.scaledReduction2 inputAux modelPointGeometry frameApproximation2 bounded_filtration_laws
  have jointInput : reductionApproximationLatticeLaws := st.jointInput inputAux
  have localLattice2 : LocalApproximationLatticeLaws := st.localLattice2 inputAux chainIndexLaws slopeControlStep jointInput
  have frameEvaluation : frameEvaluationReductionEstimates := st.frameEvaluation valueRep representationInput contractionLaws scaledReduction2 jointInput
  have renamingControl : RenamingControl := st.renamingControl inputAux stabilizerLaws2 localLattice2 frameEvaluation
  have towerBound8 : expressionValueGramUpperBound := st.towerBound8 hBaseTransfer bounded_filtration_laws valueRep renamingControl upperBound
  have corner : RectangleThreshold := st.corner modelSetup chainIndexLaws valueRep representationInput slopeControlStep orderBound3
  have pairComparison : BoundedExpressionReduction := st.pairComparison hBaseTransfer bounded_filtration_laws representationInput renamingControl
  have stageLowerBound : stageValueLowerBound := st.stageLowerBound representationInput localLattice2 frameEvaluation
  have congruence : UniformityBounds := st.congruence baseBound10 bounded_filtration_laws valueRep representationInput contractionLaws slopeStep degreeLower
    scaledReduction2 localLattice2 frameEvaluation
  have liouville : Liouville := st.liouville chainIndexLaws valueRep representationInput contractionLaws slopeControlStep orderBound3 initialData10
    renamingControl towerBound8 corner
  have reduction : FrobeniusPointReduction := st.reduction inputAux baseBound10 chainIndexLaws slopeControlStep localLattice2 frameEvaluation
  have atomBound : ExpressionAtomBound := st.atomBound
  have evaluationInput : EvaluationInput := st.evaluationInput constant_taylor_jet_closure baseBound10
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence baseBound10 atomBound
  have pairedProcess2 : ScaledShearNondegeneracyAndTranslation := st.pairedProcess2 representationInput
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components chainIndexLaws productExpansion uniform_integral_group_laws chainContraction towerEstimate weightedLowerBound
    frameBound towerComparison shearDisplacement independence2
  have finalConclusion : BoundedSlopeConclusion := st.finalConclusion atomBound evaluationInput pairedProcess2 hCombined frameExistence3
    pairComparison stageLowerBound congruence liouville reduction pairedConsequence
  have chartBounds : ParameterRegimeExists := st.chartBounds
  have chartSize : sizeGridBounds := st.chartSize preliminaryHeights
  have frameReduction2 : FrameReductionEstimates := st.frameReduction2
  have presentation2 : ContextValuationBound := st.presentation2 frameReduction2
  have auxSizes : GridPointsBase := st.auxSizes baseInput11 chartSize frameReduction2
  have liftCondition : AdmissibleScaleOfFrame := st.liftCondition frameReduction2 presentation2 auxSizes pairedProcess
  have hPullbackInput : FrameValueContextBounds := st.hPullbackInput baseBound10 frameReduction2
  have hStepConclusion3 : FrameContextLaws := st.hStepConclusion3 inputAux baseBound10 frameApproximation2 hFinalOrder frameReduction2 presentation2 liftCondition
  intro F _ _ T s m J hyp one hPar
  obtain ⟨A₀, frob⟩ := arith
  obtain ⟨d₀⟩ := degreeTheory_nonempty A₀
  obtain ⟨B, dg, hBExt⟩ := extend A₀ d₀ F frob
  obtain ⟨nm, n0, -, -⟩ := E.InfiniteDepthScaling.stageHypotheses_bounds hyp
  obtain ⟨tol, V, U, p, j₀, t, par⟩ := chartBounds F T.n m J n0 nm hPar
  obtain ⟨G⟩ := hWeighted9 F T.n (U ^ 13) n0
  obtain ⟨Ω⟩ := omega_exists F T.n n0
  obtain ⟨s₁, s₂⟩ := chartSize F _ _ _ _ _ _ _ _ G par
  obtain ⟨S₀, num, hS0Spec, sizes, -, ξ, cont⟩ := level d₀ T.n J t _ n0 par.level.1 par.level.2.1 par.level.2.2
    (fun z hz => ⟨(s₁ z hz).1, (s₁ z hz).2.1⟩) s₂
  let A : LocalExpansionData := ⟨F, A₀, d₀, B, dg⟩
  obtain ⟨S, hSSpec⟩ := intervalModel2 (A := A) S₀ ξ (additionLawsExistIff A) (S₀.kappa_nonneg3.trans num.ackermannBound2.2.1) cont
  have pre : FrameReduction (A := A) S₀ S _ _ (100 * m ^ 3) V U p j₀ J t G Ω := ⟨par, num, hS0Spec, hSSpec, sizes, hBExt⟩
  exact finalConclusion (A := A) T (frameValueContext S (100 * m ^ 3) V U j₀ J t Ω) s m _
    ⟨hPullbackInput pre, (hStepConclusion3 pre).1, (hStepConclusion3 pre).2⟩ hyp one rfl tol

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
