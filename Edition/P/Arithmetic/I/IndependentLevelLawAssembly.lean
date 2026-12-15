/- Reading edition
Combines coordinate laws, limit estimates, degree transfer laws, and fourteen auxiliary
hypotheses to establish the full collection of independence and level lifting laws.
-/

import P.Arithmetic.B.BoundedFiberReductionStatements

namespace ArithmeticCore.E.HasBoundedFibers
open ArithmeticCore.E.DegreeCompatible

theorem assemble_independent_renaming_laws (hV : wittCoordinateLaws) (hW : limitEstimateLaws) (hR : DegreeTransferLaws)
    (hBaseInputOf : IndepRenameReduction)
    (hLeftInputOf : IndepDisplacementReduction)
    (hRightInputOf : DisjointMoveReduction)
    (hCombinedInputOf : LevelStepLiftingReduction)
    (hDirectConsequenceOf : AuxiliaryLimitReduction)
    (hCombinedConsequenceOf : LevelStepConsequenceReduction)
    (hPairInputOf : IndependentApproximationReduction)
    (hPairAuxOf : InverseActionTransferReduction)
    (hJointInputOf : NearFixedTransformReduction)
    (hFollowupOf : NearFixedPairReduction)
    (hPostInputOf : NearFixedSmulReduction)
    (hMidInputOf : NearFixedOfDistReduction)
    (hLateInputOf : NearFixedMonoReduction)
    (near_fixed_comp_of_laws : NearFixedCompReduction) : IndependentRenamingLaws := by
  have hBaseInput : IndepRename := hBaseInputOf hV hW
  have hLeftInput : IndepDisplacement := hLeftInputOf hV hW
  have hRightInput : DisjointMove := hRightInputOf hV hW
  have hCombinedInput : LevelStepLifting2 := hCombinedInputOf hV hW hR hBaseInput hLeftInput hRightInput
  have hPairInput2 : LevelIndexMono := hDirectConsequenceOf hV hW
  have hCombinedConsequence : IteratedLevelLifting := hCombinedConsequenceOf hV hW hR hCombinedInput
  have hPairAux : IndependentApproximation := hPairInputOf hV hW
  have hPairCondition : InverseActionTransfer := hPairAuxOf hV hW
  have hTripleInput : NearFixedTransform := hJointInputOf hV hW hR
  have hTripleAux : NearFixedPair := hFollowupOf hV hW hR
  have hPairProperty : NearFixedOfApproxSmul := hPostInputOf hV hW
  have hPairRequirement : NearFixedOfApproxDist := hMidInputOf hV hW
  have hPairConclusion : NearFixedOfApproxMono := hLateInputOf hV hW
  have hNearFixedComp : NearFixedOfApproxLipschitzComp := near_fixed_comp_of_laws hV hW
  exact ⟨hBaseInput, hLeftInput, hRightInput, hCombinedInput, hCombinedConsequence, hPairInput2, hPairAux,
      hPairCondition, hTripleInput,
    hTripleAux, hPairProperty, hPairRequirement, hPairConclusion, hNearFixedComp⟩

end ArithmeticCore.E.HasBoundedFibers
