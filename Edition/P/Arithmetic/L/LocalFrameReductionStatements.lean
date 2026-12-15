/- Reading edition
Defines implications connecting weighted Witt estimates, coefficient descent, local
interpolation, root bounds, and frame specializations to the main arithmetic reduction.
-/

module
public import P.Arithmetic.L.LocalFrameSpecializationBounds
public import P.Arithmetic.C.CriterionImplicationChain

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Loc

def LocalReductionOfTraceAndNorm : Prop := traceAndNormPolynomial → LocalCertificateExistence

def WeightedFrameReduction : Prop :=
  ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement →
      ArithmeticCore.V.PeriodRepresentation.simpleRootWeightStatement →
      ArithmeticCore.V.PeriodRepresentation.TeichmullerInverseWeightClearing → lagrangeEvalStatement →
      filtrationPowerSumStatement → wittFiltrationRepresentation

def indicatorApproximationFromDescent : Prop := GaloisEquivariantInterpolation → orbitIndicatorInterpolant

def pointSeparationFromLocalInputs : Prop := GaloisEquivariantInterpolation → PrimeIndexSubgroupAvoidance →
    nontrivialAutomorphismMovesInteger → ForwardChain → OrbitPolynomialCoeffSeparation → unitDifferenceMovesCoefficient →
    separatingInterpolantExists

def localApproximationReduction : Prop := interpolantCoeffValuationBound → coeffValuationImpliesEvalBound → combinedLocalInterpolant

def finitePlaceInterpolationReduction : Prop :=
  valuationBoundIffPadicVal → GaloisEquivariantInterpolation → interpolantCoeffValuationBound →
      coeffValuationImpliesEvalBound → ForwardChain → separatingInterpolantExists → orbitIndicatorInterpolant →
      combinedLocalInterpolant → finitePlaceParameterChoice

def archimedeanInterpolationFromDescent : Prop := GaloisEquivariantInterpolation → archimedeanApproxInterpolant →
    archimedeanParameterChoice

def rootBoundsFromHeightInputs : Prop := denominatorClearingBound → conjugateLowerBound → integralScaledValuationBound →
    TranscendenceBasisAlgSize

def wittFrameTransferFromSplitting : Prop := wittFiltrationRepresentation →
    ArithmeticCore.V.PeriodRepresentation.WittSplittingOfSeparableReduction → wittFrameTransferStatement

def finitePlaceFrameReduction : Prop := TranscendenceBasisAlgSize → finitePlaceParameterChoice →
    PrimeValuationLogSumBound → valuationBoundIffPadicVal → finitePlaceFrameStatement

def archimedeanFrameReduction : Prop := TranscendenceBasisAlgSize → archimedeanParameterChoice → archimedeanFrameStatement

def coreReductionFromLocalInputs : Prop := LocalCertificateExistence → wittFrameTransferStatement →
    finitePlaceFrameStatement → archimedeanFrameStatement → universalWittCertificateTransfer → specializedHeightBound →
    ArithmeticCore.UniformSelection.Core.rationalImpliesAlgebraicCriterion

end ArithmeticCore.UniformSelection.Loc
