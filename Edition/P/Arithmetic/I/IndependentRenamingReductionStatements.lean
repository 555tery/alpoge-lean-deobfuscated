/- Reading edition
Defines reductions from the underlying hypotheses and degree transfer laws to
independence, displacement, level iteration, and near fixed point estimates.
-/

import P.Arithmetic.I.IndependentRenamingAndNearFixedLaws
import P.Arithmetic.D.DegreeTransferAndWittRepresentationLaws
import P.Arithmetic.I.IntegerCoordinateApproximationLaws
import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

namespace ArithmeticCore.E.HasBoundedFibers
open ArithmeticCore.E.DegreeCompatible

def IndepRenameReduction : Prop := wittCoordinateLaws → limitEstimateLaws → IndepRename
def IndepDisplacementReduction : Prop := wittCoordinateLaws → limitEstimateLaws → IndepDisplacement
def DisjointMoveReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DisjointMove
def LevelStepLiftingReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → IndepRename →
    IndepDisplacement → DisjointMove → LevelStepLifting2
def AuxiliaryLimitReduction : Prop := wittCoordinateLaws → limitEstimateLaws → LevelIndexMono
def LevelStepConsequenceReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws →
    LevelStepLifting2 → IteratedLevelLifting
def IndependentApproximationReduction : Prop := wittCoordinateLaws → limitEstimateLaws → IndependentApproximation
def InverseActionTransferReduction : Prop := wittCoordinateLaws → limitEstimateLaws → InverseActionTransfer
def NearFixedTransformReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → NearFixedTransform
def NearFixedPairReduction : Prop := wittCoordinateLaws → limitEstimateLaws → DegreeTransferLaws → NearFixedPair
def NearFixedSmulReduction : Prop := wittCoordinateLaws → limitEstimateLaws → NearFixedOfApproxSmul
def NearFixedOfDistReduction : Prop := wittCoordinateLaws → limitEstimateLaws → NearFixedOfApproxDist
def NearFixedMonoReduction : Prop := wittCoordinateLaws → limitEstimateLaws → NearFixedOfApproxMono
def NearFixedCompReduction : Prop := wittCoordinateLaws → limitEstimateLaws → NearFixedOfApproxLipschitzComp

end ArithmeticCore.E.HasBoundedFibers
