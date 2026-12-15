/- Reading edition
Combines the scaling model, structural laws, and auxiliary parameter estimates to
establish lifted constraints using dimension bounds and the stage scale 100m³.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.L.LiftedRuleRealizationCriteria
import P.Arithmetic.D.DegreeEstimateConstant2000
import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.CoordinateModels.E.EventualSpreadLevelWitnesses

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem combine_scaling_components (chainLaws : layeredChainIndexLaws) (ref : boundedProductExpansionExistence) (good : ExistsGrowthPrimeAvoidingDivisor) (localShiftPoint : ForwardChainAndDisplacementOfGrowth) (top : LocalValueUpperBoundOfGrowth)
    (auxiliary_structure_of_components : expansionWeightedLowerBound) (small : smallShearDisplacementExistence) (upperRay : towerPointComparisonBounds) (shearMatrix : towerPointShearDisplacementBound) (exists_uniform_gram_eq : exponentBoundsAndShearRenamings) :
    primeFrameExistenceAvoidingDivisors := by
  intro A d n ι _ _ K dep τ hK sh hShiftSpec M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, hm, clean⟩ := good K dep τ hK sh R hShiftSpec M hc hM hM'
  obtain ⟨hEntrywise, mv, hMvSpec, off⟩ := exists_uniform_gram_eq K dep τ hK.num sh R q m hq
  have r := chainLaws K dep τ hK.num sh
  have hTrueAddLeFalse : ∀ β, (budget K dep ∘ base_proof K dep τ) (β, true) + K.hXAux ≤ (budget K dep ∘ base_proof K dep τ) (β, false) := fun β => by
    have e := r.hChainLevel β _ (r.hRowBounds (G.SignedDigitExpansion.slot β)).2.1
    have hIndexJ : 0 ≤ K.J := le_trans (by positivity) hK.num.powerBound3
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L := by unfold ValueContext.L; positivity
    change K.hXAux + K.hXAux ≤ budget K dep (chainIndex K dep β (slotExponent K τ (G.SignedDigitExpansion.slot β)))
    linarith [hK.num.xs2.2.2.2.1]
  refine ⟨⟨q, R.point2 q m, R.F, budget K dep ∘ base_proof K dep τ, fun l => m * slotExponent K τ l, mv, hq.mem,
    ((A.pl q).center_properties _ 0).2.1, R.hFrameFixed2, fun α => r.size _, hTrueAddLeFalse, hEntrywise, hMvSpec, fun z hz => (off z hz).2,
    (localShiftPoint K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, auxiliary_structure_of_components K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, hm, fun ω hω hτ => ⟨R.towerSpan q m ω, ((A.pl q).center_properties _ 0).2.1,
    upperRay K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      shearMatrix K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem stage_constraints_of_preliminaries (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) {A : ArithmeticModel} {d : DegreeTheory A} {T : RuleSystem} {S : FrobeniusData d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : CoordinateModels.InfiniteDepthScaling} (pre : FrameReduction S b C J t (100 * m ^ 3)) (hyp : LiftedConstraints.satisfiesStageHypotheses T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : LiftedConstraints.liftedModelPrimeRealization T s m Q' J := by
  have frameReduction2 : FrameReductionEstimates := st.frameReduction2 infinite_depth_scaling_laws
  have stepTwo : frameNumericalBounds := st.stepTwo infinite_depth_scaling_laws frameReduction2
  have stepThree : frameBoundedRepresentationExistence := st.stepThree infinite_depth_scaling_laws frameReduction2 stepTwo
  have stepFour : framePrimePowerTransvectionControl := st.stepFour infinite_depth_scaling_laws frameReduction2 stepTwo
  have stepFive : frameShiftedTransvectionBound := st.stepFive infinite_depth_scaling_laws frameReduction2 stepTwo
  have bounded_filtration_laws : UniversalFiltrationBounds := st.bounded_filtration_laws infinite_depth_scaling_laws
  have valueRep : UniversalLocalFactorNetworkLaws := st.valueRep infinite_depth_scaling_laws bounded_filtration_laws
  have auxiliaryInput : gradedFamilyOfGeodesicProfile := st.auxiliaryInput infinite_depth_scaling_laws
  have orderBound3 : representationMetricEstimates := st.orderBound3 infinite_depth_scaling_laws bounded_filtration_laws
  have sideInput : coordinateShearRenamingExistence := st.sideInput infinite_depth_scaling_laws
  have stepInput : coordinateShearInvariance := st.stepInput infinite_depth_scaling_laws
  have contractionLaws : pairedWeightShearInvariance := st.contractionLaws infinite_depth_scaling_laws stepInput
  have contraction3 : singleStepContractionLaws := st.contraction3 infinite_depth_scaling_laws
  have integralRep2 : IntegralRepresentation := st.integralRep2 infinite_depth_scaling_laws valueRep auxiliaryInput orderBound3
  have upperBound : upperLengthBound := st.upperBound infinite_depth_scaling_laws
  have initialData10 : localLiouvilleInequality := st.initialData10 infinite_depth_scaling_laws
  have chainIndexLaws : layeredChainIndexLaws := st.chainIndexLaws infinite_depth_scaling_laws
  have projection3 : layeredChainShearLaws := st.projection3 infinite_depth_scaling_laws chainIndexLaws
  have layeredWeight : layeredWeightEstimates := st.layeredWeight infinite_depth_scaling_laws chainIndexLaws
  have firstStep : supportedWeightExtensionBound := st.firstStep infinite_depth_scaling_laws chainIndexLaws layeredWeight
  have productExpansion : boundedProductExpansionExistence := st.productExpansion infinite_depth_scaling_laws chainIndexLaws valueRep
  have uniform_integral_group_laws : ExistsGrowthPrimeAvoidingDivisor := st.uniform_integral_group_laws infinite_depth_scaling_laws chainIndexLaws bounded_filtration_laws integralRep2
  have layeredContraction : LayeredContractionConclusion := st.layeredContraction infinite_depth_scaling_laws chainIndexLaws contraction3
  have chainContraction : ForwardChainAndDisplacementOfGrowth := st.chainContraction infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3 contraction3 layeredContraction
  have degreeBound26 : RenamedShearBound := st.degreeBound26 infinite_depth_scaling_laws chainIndexLaws projection3 auxiliaryInput
  have towerHeight : NegLocalValueFunctionalBoundsOfGrowth := st.towerHeight infinite_depth_scaling_laws chainContraction
  have towerEstimate : LocalValueUpperBoundOfGrowth := st.towerEstimate infinite_depth_scaling_laws bounded_filtration_laws chainContraction degreeBound26 towerHeight
  have weightedLowerBound : expansionWeightedLowerBound := st.weightedLowerBound infinite_depth_scaling_laws chainIndexLaws layeredWeight firstStep valueRep auxiliaryInput orderBound3
  have frameBound : smallShearDisplacementExistence := st.frameBound infinite_depth_scaling_laws chainIndexLaws projection3 sideInput chainContraction
  have towerComparison : towerPointComparisonBounds := st.towerComparison infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3
  have shearDisplacement : towerPointShearDisplacementBound := st.shearDisplacement infinite_depth_scaling_laws chainIndexLaws valueRep auxiliaryInput orderBound3 stepInput
  have independence2 : exponentBoundsAndShearRenamings := st.independence2 infinite_depth_scaling_laws chainIndexLaws projection3 sideInput
  have independentInput : nearFixedUnderInverseRenaming := st.independentInput infinite_depth_scaling_laws
  have pairedProcess2 : ScaledShearNondegeneracyAndTranslation := st.pairedProcess2 infinite_depth_scaling_laws
  have stabilizerLaws2 : reductionStabilizerLaws := st.stabilizerLaws2 infinite_depth_scaling_laws pairedProcess2
  have degreeLower : weightedDegreeLowerBound := st.degreeLower infinite_depth_scaling_laws chainIndexLaws layeredWeight bounded_filtration_laws valueRep auxiliaryInput orderBound3
  have uniformInput : existsStepWithValueLowerBound := st.uniformInput infinite_depth_scaling_laws bounded_filtration_laws valueRep
  have frameExistence3 : frameEvaluationExistence := st.frameExistence3 infinite_depth_scaling_laws chainIndexLaws layeredWeight valueRep auxiliaryInput orderBound3 bounded_filtration_laws uniformInput
  have scaledReduction2 : scaledStepReductionEstimate := st.scaledReduction2 infinite_depth_scaling_laws layeredWeight bounded_filtration_laws pairedProcess2
  have jointInput : reductionApproximationLatticeLaws := st.jointInput infinite_depth_scaling_laws
  have localLattice2 : LocalApproximationLatticeLaws := st.localLattice2 infinite_depth_scaling_laws chainIndexLaws auxiliaryInput jointInput
  have frameEvaluation : frameEvaluationReductionEstimates := st.frameEvaluation infinite_depth_scaling_laws valueRep contractionLaws scaledReduction2 jointInput
  have renamingControl : RenamingControl := st.renamingControl infinite_depth_scaling_laws stabilizerLaws2 localLattice2 frameEvaluation
  have towerBound8 : expressionValueGramUpperBound := st.towerBound8 infinite_depth_scaling_laws bounded_filtration_laws valueRep renamingControl upperBound
  have corner : RectangleThreshold := st.corner infinite_depth_scaling_laws chainIndexLaws valueRep auxiliaryInput orderBound3
  have pairComparison : BoundedExpressionReduction := st.pairComparison infinite_depth_scaling_laws bounded_filtration_laws independentInput renamingControl
  have stageLowerBound : stageValueLowerBound := st.stageLowerBound infinite_depth_scaling_laws localLattice2 frameEvaluation
  have congruence : UniformityBounds := st.congruence infinite_depth_scaling_laws chainIndexLaws layeredWeight bounded_filtration_laws valueRep contractionLaws degreeLower scaledReduction2 localLattice2 frameEvaluation
  have liouville : Liouville := st.liouville infinite_depth_scaling_laws chainIndexLaws valueRep contractionLaws auxiliaryInput orderBound3 initialData10 renamingControl towerBound8 corner
  have reduction : FrobeniusPointReduction := st.reduction infinite_depth_scaling_laws chainIndexLaws auxiliaryInput localLattice2 frameEvaluation
  have atomBound : ExpressionAtomBound := st.atomBound infinite_depth_scaling_laws
  have evaluationInput : EvaluationInput := st.evaluationInput infinite_depth_scaling_laws
  have pairedConsequence : BoundedCoreSlope := st.pairedConsequence infinite_depth_scaling_laws atomBound evaluationInput
  have hCombined : primeFrameExistenceAvoidingDivisors := combine_scaling_components chainIndexLaws productExpansion uniform_integral_group_laws chainContraction towerEstimate weightedLowerBound
    frameBound towerComparison shearDisplacement independence2
  have finalConclusion : BoundedSlopeConclusion := st.finalConclusion infinite_depth_scaling_laws atomBound evaluationInput pairedProcess2 hCombined frameExistence3 pairComparison stageLowerBound congruence liouville reduction pairedConsequence
  exact finalConclusion T (frameValueContext S b J t (100 * m ^ 3)) s m Q' ⟨stepTwo _ _ _ _ _ _ pre, stepThree _ _ _ _ _ _ pre,
    stepFour _ _ _ _ _ _ pre, stepFive _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem stageHypotheses_bounds {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hyp : LiftedConstraints.satisfiesStageHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hmLeCube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem lifted_constraints_of_scaling_model (model : HasGaussianFiltrationModel) (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (st : AuxiliaryParameterEstimates) : LiftedConstraints.uniformLiftedModelRealization importedAuxiliaryConstant := by
  obtain ⟨modelData⟩ := model
  obtain ⟨A⟩ := cone_input_of_imported_model modelData
  obtain ⟨d⟩ := degreeTheory_nonempty A
  intro T s m wf tau hk hA he hN hmN J hIndexJ
  have hyp : LiftedConstraints.satisfiesStageHypotheses T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, hModelBound⟩ := stageHypotheses_bounds hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.auxiliary_constant_growth_bounds infinite_depth_scaling_laws T.n m J nm hIndexJ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hScalingBound, hScalingSpec, -⟩ := infinite_depth_scaling_laws.isWellFormed
  obtain ⟨W, rfl, -⟩ := hScalingBound d 2000 2000 (DegreeConstants.degree_estimates_two_thousand d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.chartSize infinite_depth_scaling_laws T.n W.b W.C _ W.c₀ W.J W.t W.special_linear hQ hModelBound t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := hScalingSpec W _ s₁ s₂
  exact stage_constraints_of_preliminaries infinite_depth_scaling_laws st ⟨num, c₀ ▸ W.special_linear, hQ, n0, hModelBound, t₂, sizes⟩ hyp t₃

end ArithmeticCore.E.InfiniteDepthScaling
