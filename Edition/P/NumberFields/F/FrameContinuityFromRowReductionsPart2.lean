/- Reading edition
Combines Teichmüller digit expansions, expanded frame averaging, auxiliary row estimates,
and the single-row reduction to derive continuity from frame combination laws.
-/

import P.NumberFields.S.SingleRowBoundByExpandedAveragingPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem frame_continuity_of_row_estimates (digits : teichmullerExpansionModPow) (limStep : ExpandedFrameAveraging) (leaf : AuxiliaryWittRowDistanceBound)
    (rowMatrix : SingleRowBoundOfAveraging) (reduce : FrameDistanceOfSingleRow) : FrameContinuityOfCombinationLaws := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (rowMatrix lim digits limStep leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
