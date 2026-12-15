/- Reading edition
Combines shear and diagonal invariance with Gram, restriction, and normalization results
to derive frame combination laws from frame transport.
-/

import P.NumberFields.L.LabelSymmetryAndFrameLawAssemblyPart2
import P.NumberFields.T.TeichmullerShearsAndPrincipalUnitsPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open ArithmeticCore.NumberFields

theorem principal_unit_law_of_shear_laws (frameLinearity : FrameLinearityOfTransport) (gram : FrameGramOfTransport) (sub : RowRestrictionOfTransport) (leftInvariance : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (frobeniusInput : TeichmullerShearInvariance) (one : PrincipalUnitDiagonalReduction) : PrincipalUnitDiagonalOfTransport :=
  fun lim => one lim frameLinearity sub gram leftInvariance teichmuller2 frobeniusInput

theorem combination_laws_of_transport_inputs (frameLinearity : FrameLinearityOfTransport) (gram : FrameGramOfTransport) (sub : RowRestrictionOfTransport) (normal : GaussianLimitsOfFrameTransport) (leftInvariance : LeftInvarianceOfTransport)
    (teichmuller2 : TeichmullerDiagonalOfTransport) (frobeniusInput : TeichmullerShearInvariance) (one : PrincipalUnitDiagonalReduction) (unit : UnitRowInvarianceOfDiagonalLaws)
    (auxData7 : ShearBaseOfUnitInvariance) (shearMatrix : AdmissibleRowAdditionInvariance) : FrameCombinationLawsOfTransport :=
  frame_laws_of_transport_inputs frameLinearity gram sub normal leftInvariance teichmuller2
    (principal_unit_law_of_shear_laws frameLinearity gram sub leftInvariance teichmuller2 frobeniusInput one) unit auxData7 shearMatrix

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
