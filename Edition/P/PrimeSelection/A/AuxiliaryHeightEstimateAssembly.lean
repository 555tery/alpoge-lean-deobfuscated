/- Reading edition
Combines cell representations, approximate lifts, coefficient projections, scale
inequalities and measure bounds to establish the auxiliary height estimate.
-/

import P.PrimeSelection.G.GradedCoordinateBlockEstimates
import P.PrimeSelection.E.ExplicitParameterBounds
import P.PrimeSelection.G.GaussianStripBoxMassBounds
import P.PrimeSelection.C.CoarsenedGradingWittLift
import P.PrimeSelection.W.WittAuxiliaryEstimateAssembly
import P.PrimeSelection.L.LiftLevelSandwichProof
import P.PrimeSelection.G.GaussianTailControlForMixedFiltration
import P.PrimeSelection.E.EventualCoarseGradedLift
import P.PrimeSelection.K.KernelBoundsForCoordinateProducts
import P.PrimeSelection.G.GaussianCoordinateSumConcentration
import P.PrimeSelection.L.LiftedSubspaceDimensionBounds
import P.PrimeSelection.R.RelativeDimensionPreimageEstimate
import P.PrimeSelection.C.CongruentWittConstraintTransfer
import P.PrimeSelection.G.GaussianStripDimensionFormula
import P.PrimeSelection.W.WittVanishingAndDualWeightInclusion
import P.PrimeSelection.R.ReductionVanishingViaCoefficients
import P.PrimeSelection.G.GridCornerScaleInequalities
import P.PrimeSelection.G.GradedWittActionsAndNilpotence
import P.PrimeSelection.T.TranslatedCellsRespectGrading
import P.PrimeSelection.W.WeightedWittPolynomialDivision
import P.PrimeSelection.J.JoinedConstraintWeightEstimates
import P.PrimeSelection.U.UniformBoundedWittIndexChoice
import P.PrimeSelection.L.LatticeExpressionDistanceControl
import P.PrimeSelection.W.WittCoefficientOperatorConstruction

namespace ArithmeticCore.PrimeBounds

theorem local_estimate : AuxiliaryEstimate auxiliaryHeight :=
  @assembleLocalEstimate extendWithThresholds uniformLiftScale traceOfCellSets assembleApproximateLifts
      constructCellRepresentation monomialShiftAndUnits
    constructCoefficientProjections liftLengthBounds scaleInequalities slabMeasureBound boxMeasureBounds
        liftWeightBounds liftThresholdBounds liftWordBounds coordinateKernelBound
    boxKernelLowerBound lowWeightProjectionVanishes pointInTranslatedSpan upperRelativeBound lowerRelativeBound
        localDivision transferCongruentPoints explicitHeightBounds combineLocalBounds

end ArithmeticCore.PrimeBounds
