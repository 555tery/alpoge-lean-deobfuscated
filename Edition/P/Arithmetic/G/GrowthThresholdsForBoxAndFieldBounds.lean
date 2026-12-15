/- Reading edition
Defines growth thresholds from three to eight jumps for box estimates, transfer
certificates, field genus bounds, system reduction and implicit derivative heights.
-/

module
public import P.Arithmetic.I.IteratedJumpEstimateThreshold

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.Main7

def ThreeJumpBoxEstimates : Prop := HoldsAboveIteratedJump 3 Size2.BoxEstimates

def ThreeJumpEffectiveConclusion : Prop := HoldsAboveIteratedJump 3 ImportedModelRelationBound

def FourJumpInputs : Prop := HoldsAboveIteratedJump 4 Inputs

def SevenJumpCombinedHypothesis : Prop := HoldsAboveIteratedJump 7 EffectiveHeightBounds2

def EightJumpTwoVarietyStatement : Prop := HoldsAboveIteratedJump 8 TwoVarietyStatement

def EightJumpBoxConsequence : Prop := HoldsAboveIteratedJump 8 SpecialisedFrameBound

def EightJumpAllDegreeTransfer : Prop := HoldsAboveIteratedJump 8 fun G => TransferCertificate.PeriodTransferForDegrees G fun _ => True

def EightJumpAuxiliaryEstimate : Prop := HoldsAboveIteratedJump 8 RegularStateReduction

def EightJumpFieldGenusBound : Prop := HoldsAboveIteratedJump 8 Field.FieldGenusBound

def EightJumpFieldEstimate : Prop := HoldsAboveIteratedJump 8 polynomialFamilyBounds

def EightJumpReductionEstimate : Prop := HoldsAboveIteratedJump 8 PolynomialSystemEstimate

def EightJumpSystemReduction : Prop := HoldsAboveIteratedJump 8 SystemReduction

def EightJumpSystemBound : Prop := HoldsAboveIteratedJump 8 ExceptionalOfGridBoundaryExceptional

def EightJumpImplicitDerivativeHeight : Prop := HoldsAboveIteratedJump 8 Lang2.ImplicitDerivativeHeightBound

def EightJumpLangSumBound : Prop := HoldsAboveIteratedJump 8 fun G => Lang2.SpecializationHeightWithDiscriminant G (growthValue G)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
