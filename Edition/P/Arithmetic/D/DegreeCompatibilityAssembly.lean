/- Reading edition
Combines coordinate and limit hypotheses with transfer and approximation implications to
assemble the intermediate laws and derive the two final parameter conclusions.
-/

import P.Arithmetic.D.DegreeTransferReductionStatementsPart2

namespace ArithmeticCore.E.DegreeCompatible

theorem assemble_degree_transfer_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws)
    (hInitialStep5 : GeodesicGradingReduction)
    (hEarlyStep : GradedTransvectionReduction)
    (hPreTransfer : GradedMatrixTransferReduction)
    (hTransferStep : HeightTransferReduction)
    (hTransferInputStep : CombinationBoundsReduction)
    (hGramIds : CombinationGramIdentitiesReduction)
    (hPreComb : GramDistanceBlockBoundReduction)
    (hCombLaws : CombinationActionReduction)
    (hRenaming2 : SingleWeightTransferReduction)
    (hCombined15 : LogWeightedPrimeTransferReduction)
    (hMidStep3 : ApproximationMonoReduction)
    (hApproxMap : ApproximationCenteringReduction)
    (hIntermediateStep6 : UniformRenamingApproxReduction)
    (hRefineStep : ActionTransferReduction)
    (hRefineBase : AdaptedApproximationReduction)
    (hOrderBase3 : ApproximationChangeTargetReduction)
    (hOrderStep2 : ApproximationChangeFamilyReduction)
    (hPreHeight : CoordinateTransferReduction)
    (hHeightTransfer3 : PairedHeightTransferReduction)
    (hPrimeCond : ApproxDistanceWitnessReduction)
    (hApproxStep2 : WittCenteringReduction)
    (hLocalInput10 : WittZeroExtensionReduction)
    (hLocalStep : WittTransvectionReduction)
    (hPreShift : WittDiagonalScalingReduction)
    (hShiftStep : WittAdditionReduction)
    (hPreJoint : WittSmulReduction)
    (hJointStep : WittDistanceAndGramReduction)
    (hCompanionStep : WittNormAndMomentReduction)
    (hPairedBase : WittAlternateCombinationReduction)
    (hPrePaired : FunctionTransferReduction)
    (hPairedStep : CenteredGramEstimateReduction)
    (hPenultimate : DegreeRenamingReduction)
    (degree_nat_scaling_of_laws : DegreeNatScalingReduction) :
    DegreeTransferLaws := by
  have hVWCondition2 : GradedFamilyOfGeodesicProfile := hInitialStep5 hV hW
  have hVWProperty : GradedFamilyTransvection := hEarlyStep hV hW
  have hTransferSetup : GradedFamilyMatrixTransfer := hPreTransfer hV hW
  have transfer : HeightTransfer2 := hTransferStep hV hW
  have hTransferInput : PrimePowerCombinationBounds := hTransferInputStep hV hW
  have hCombinationGramIdentities : CombinationGramIdentities := hGramIds hV hW
  have hCombinationProperty : GramDistanceBlockBound := hPreComb hV hW
  have hCombinationActionLaws : CombinationActionLaws := hCombLaws hV hW
  have hActionTransfer : RenamingCombinationConsequences := hRenaming2 hV hW hTransferInput hCombinationActionLaws
  have hCombinedTransfer : LogWeightedPrimeTransfer := hCombined15 hV hW transfer hTransferInput hCombinationActionLaws hActionTransfer
  have hApproximationSetup : ApproximationMono := hMidStep3 hV hW
  have hApproxMapBoth : ApproximationCentering := hApproxMap hV hW
  have hApproximationInput : UniformRenamingApproximation := hIntermediateStep6 hV hW
  have hDerivedApproximation : ActionTransfer := hRefineStep hV hW hApproximationInput
  have hVWEstimate : ApproximationAdaptedTransfer := hRefineBase hV hW
  have hVWBound : ApproximationChangeTarget := hOrderBase3 hV hW
  have hVWRelation2 : ApproximationChangeFamily := hOrderStep2 hV hW
  have hPairedSetup : CoordinateTransferPrecondition := hPreHeight hV hW
  have hPairedHeightEstimate : PairedHeightTransfer := hHeightTransfer3 hV hW transfer
  have hPairedPrimeEstimate : ApproximationDistanceWitness := hPrimeCond hV hW transfer
  have hApproxMapConsequence : WittRepresentationCentering := hApproxStep2 hV hW hApproxMapBoth
  have hVWCondition3 : WittRepresentationZeroExtension := hLocalInput10 hV hW
  have hVWProperty2 : WittRepresentationTransvection := hLocalStep hV hW
  have hPairedInput : WittRepresentationDiagonalScaling := hPreShift hV hW
  have hPairedConsequence : WittRepresentationAddition := hShiftStep hV hW hPairedHeightEstimate
  have hJointSetup : WittRepresentationSmul := hPreJoint hV hW
  have hJointTransfer : WittDistanceAndGramBounds := hJointStep hV hW transfer hCombinationGramIdentities hPairedPrimeEstimate
  have hGramConsequence : WittNormAndFirstMomentBounds := hCompanionStep hV hW hCombinationGramIdentities
  have hVWRelation : WittAlternateCombinationApprox := hPairedBase hV hW
  have hVWCondition : FunctionTransfer := hPrePaired hV hW
  have hJointConsequence : JointEstimateCombination := hPairedStep hV hW hJointTransfer hGramConsequence
  have hVWProperty3 : DegreeRenamingInvariance := hPenultimate hV hW
  have nat_smul_degree_le : DegreeNatScalingBound := degree_nat_scaling_of_laws hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

theorem assemble_degree_conclusions (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws) (hGeodesicReduction : GeodesicGradingEstimateReduction)
    (hAdditionalInput : WittMassEstimateReduction) :
    DegreeTransferConsequences :=
  ⟨hGeodesicReduction hV hW hR, hAdditionalInput hV hW hR⟩

end ArithmeticCore.E.DegreeCompatible
