/- Reading edition
Formulates how filtration approximation, Teichmüller expansion, expanded frame averaging
and auxiliary Witt row estimates imply the single-row distance bound.
-/

import P.NumberFields.W.WittRowDistanceAndFrameContinuityPart2
import P.NumberFields.E.ExpandedFrameAveragingReductionPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.NumberFields

def SingleRowBoundOfAveraging : Prop := FiltrationApproximationLaws → teichmullerExpansionModPow →
    ExpandedFrameAveraging → AuxiliaryWittRowDistanceBound →
  ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → ∀ κ₁ l, PrimePowerCombinationLaws ζ κ κ₁ l →
      SingleRowDistanceBound ξ l

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
