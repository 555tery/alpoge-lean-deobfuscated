/- Reading edition
Combines multiplication, congruence, transvection, and column scaling results to obtain
transport, then assembles the hypotheses for frame combination laws.
-/

import P.NumberFields.W.WittLabelSymmetryAndFrameTransportPart2
import P.NumberFields.F.FrameTransportConsequencesPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem frame_transport_of_symmetry_inputs (mul : LabelSymmetryMonoidLaws) (congr : LabelSymmetryCongruence) (totalVariationDistance : IntegralTransvectionSymmetry) (sc : TeichmullerDiagonalSymmetry)
    (fin : FrameTransportOfDetOneSymmetry) : FrameTransportOfGenerationAndCompletion := by
  intro ctx frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (ctx p n B (fun g => HasLabelSymmetry ξ g) (fun a b c hab => totalVariationDistance p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem frame_laws_of_transport_inputs (frameLinearity : FrameLinearityOfTransport) (gram : FrameGramOfTransport) (sub : RowRestrictionOfTransport) (normal : GaussianLimitsOfFrameTransport) (leftInvariance : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (one : PrincipalUnitDiagonalOfTransport) (unit : UnitRowInvarianceOfDiagonalLaws) (auxData7 : ShearBaseOfUnitInvariance) (shearMatrix : AdmissibleRowAdditionInvariance) :
    FrameCombinationLawsOfTransport := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : FrameUnitRowInvariance ξ := unit lim leftInvariance teichmuller2 one p W n ζ ξ κ hn hp ex rule tr
  have as : FrameWeightAdditivity ξ ∧ FrameWeightHomogeneity ξ := frameLinearity lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.hEquivariant, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shearMatrix lim leftInvariance auxData7 p W n ζ ξ κ hn hp ex rule tr u⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
