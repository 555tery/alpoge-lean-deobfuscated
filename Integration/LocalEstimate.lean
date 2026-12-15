import Integration.CoordinateKernel
import Integration.LocalParameters
import Integration.LocalGeometry
import Integration.LocalArithmetic
import P.M72799
import P.M77216
import Integration.LiftWeightBounds
import P.M86419
import P.M73290
import Integration.BoxKernel
import Integration.LowWeightProjection
import Integration.RelativeLowerBound
import Integration.LiftThresholdBounds
import Integration.TranslatedSpan
import Integration.GridShifts
import Integration.CellTrace
import Integration.RelativeUpperBound
import P.M75652
import Integration.LiftWordBounds
import Integration.CoefficientProjections

/-!
# Assemble the local estimate at the explicit auxiliary height

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M02305.
The statement in P.M67108, lines 54–61, bounds a local construction using
the explicit height F(c,n,E) from lines 6–8. The coefficients of that height
matter later because the argument for polynomial growth involves F².

This module names each input by its role in P.M57609, lines 12–129.
The constructor there first combines cell approximations with estimates
for lifted weights and words. Its upper bound uses a point in a translated
span. Its lower bound uses the size of a box outside a kernel and vanishing
of low-weight projections. Local division, congruence and the explicit
height inequalities then supply the final comparison.

Integration.LocalParameters and Integration.LocalGeometry supply the
scale, height, slab and box bounds from the standalone translation.
Integration.LocalArithmetic supplies local division and congruence transfer.
Integration.TranslatedSpan turns common vanishing into a span inclusion.
Integration.LowWeightProjection supplies lift length bounds and the
vanishing of low-weight projections. Integration.GridShifts proves the
monomial shift law and invertibility for constant coefficient one.
Integration.CoefficientProjections constructs the operators used in
the low-weight projection proof. Integration.LiftWordBounds propagates
the threshold error through joins and meets, keeping weight atoms exact.
Integration.LiftWeightBounds and Integration.LiftThresholdBounds
supply the two atomic bounds. Integration.CoordinateKernel and
Integration.BoxKernel bound the length lost to one shift and to the
product of all shifts. Integration.RelativeUpperBound and
Integration.RelativeLowerBound turn the span and kernel estimates
into bounds on relative length. Integration.CellTrace shows that the trace of a
subspace split by the measurable cells is graded. Other inputs come from project 11.
-/

namespace RationalAbcReading.Original

open w439130.w873140 renaming
  w779380 → LocalEstimateAt,
  w885786 → originalAuxiliaryHeight,
  w810608 → assembleLocalEstimate

-- Source references follow the argument order of the constructor.
open w439130.w873140 renaming
  w514697 → extendWithThresholds,          -- P.M86419, line 196
  w298438 → uniformLiftScale,              -- P.M75652, line 34
  w825460 → assembleApproximateLifts,      -- P.M73290, line 232
  w662427 → constructCellRepresentation,   -- P.M72799, line 384
  w081014 → combineLocalBounds             -- P.M77216, line 86

-- Project 11 · P.M02305 · lines 28–31
theorem local_estimate : LocalEstimateAt originalAuxiliaryHeight :=
  @assembleLocalEstimate
    extendWithThresholds uniformLiftScale traceOfCellSets
    assembleApproximateLifts constructCellRepresentation
    monomialShiftAndUnits constructCoefficientProjections liftLengthBounds
    scaleInequalities slabMeasureBound boxMeasureBounds
    liftWeightBounds liftThresholdBounds liftWordBounds
    coordinateKernelBound boxKernelLowerBound lowWeightProjectionVanishes
    pointInTranslatedSpan upperRelativeBound lowerRelativeBound
    localDivision transferCongruentPoints
    explicitHeightBounds combineLocalBounds

end RationalAbcReading.Original
