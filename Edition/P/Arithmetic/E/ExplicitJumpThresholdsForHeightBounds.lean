/- Reading edition
Defines jump thresholds for rational extensions, cutoffs, exceptional points, height
bounds and algebraic relations, together with matrix height monotonicity and computability
requirements.
-/

module
public import P.Arithmetic.A.ArithmeticGrowthStartingBounds

@[expose] public section

namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.Main7 SubstMap HeightTransfer2 Compatibility

def baseGrowthHypotheses : Prop := ArithmeticStartingBounds ackermannStartingBound

def TwoJumpBoundedRationalExtension : Prop := HoldsAboveArithmeticJumps 0 fun G => Good G → HoldsAbove (jump2^[2] G) (RationalExtensionExistence G)

def FourJumpAuxiliaryBound : Prop := HoldsAboveArithmeticJumps 4 RationalRowTransformBound

def FourJumpCutoffBound : Prop := HoldsAboveArithmeticJumps 4 CutoffBound

def EightJumpTangentExceptional : Prop := HoldsAboveArithmeticJumps 8 ExceptionalOfLargePlaceLogJacobianSum

def NineJumpHeightBounds : Prop := HoldsAboveArithmeticJumps 9 CombinedArithmeticBounds

def TenJumpReductionInput : Prop := HoldsAboveArithmeticJumps 10 RationalTangentPlaceSumBound

def TenJumpHeightConsequence : Prop := HoldsAboveArithmeticJumps 10 AdmissiblePairPlaceSumBound

def TenJumpReductionConclusion : Prop := HoldsAboveArithmeticJumps 10 ShiftedDimensionBounds

def TenJumpDiagonalLangBound : Prop := HoldsAboveArithmeticJumps 10 fun G => Lang2.NormalizedSpecializationHeightBound G G

def OneJumpPreliminaryBound : Prop := HoldsAboveArithmeticJumps 1 BoundedAlgebraicElementCount

def OneJumpAlgebraicRootSize : Prop := HoldsAboveArithmeticJumps 1 AlgebraicRootSizeBound

def OneJumpAlgebraicEstimate : Prop := HoldsAboveArithmeticJumps 1 MinimalPolynomialSizeBound

def OneJumpAuxiliaryEstimate : Prop := HoldsAboveArithmeticJumps 1 ValuationToAbsoluteValueTransfer

def OneJumpBoundedKernelVector : Prop := HoldsAboveArithmeticJumps 1 SmallKernelVectorBound

def OneJumpRegularCoordinateRelation : Prop := HoldsAboveArithmeticJumps 1 RegularPointHeightBound

def OneJumpSpecializedRelationTransfer : Prop := HoldsAboveArithmeticJumps 1 AuxPolynomialForTranscendenceBasis

def MatrixHeightBoundMonotonicity : Prop := ∀ (d : ℕ) (e C e' C' : ℕ → ℕ), (∀ n, e n ≤ e' n) → (∀ n, C n ≤ C' n) →
  HeightFunctions.MatrixHeightBound d e C → HeightFunctions.MatrixHeightBound d e' C'

def LangHeightBoundReduction : Prop := Lang2.NormalizedHeightFromSections

def CombinedBoundComputable : Prop := Computable strongAckermannBound

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds
