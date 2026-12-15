import P.M28370
import Integration.LocalParameters
import Integration.LocalGeometry
import Integration.LocalArithmetic
import P.M72799
import P.M77216
import P.M83101
import P.M86419
import P.M73290
import P.M43350
import Integration.LowWeightProjection
import P.M68730
import P.M16142
import Integration.TranslatedSpan
import Integration.GridShifts
import P.M55470
import P.M76110
import P.M75652
import P.M83716
import P.M76710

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
The other inputs come from project 11.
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
  w150068 → traceOfCellSets,               -- P.M55470, line 64
  w825460 → assembleApproximateLifts,      -- P.M73290, line 232
  w662427 → constructCellRepresentation,   -- P.M72799, line 384
  w295783 → constructCoefficientProjections, -- P.M76710, line 335
  w006023 → liftWeightBounds,              -- P.M83101, line 74
  w951539 → liftThresholdBounds,           -- P.M16142, line 90
  w203591 → liftWordBounds,                -- P.M83716, line 31
  w250036 → coordinateKernelBound,         -- P.M28370, line 150
  w824233 → boxKernelLowerBound,           -- P.M43350, line 83
  w468892 → upperRelativeBound,            -- P.M76110, line 104
  w309904 → lowerRelativeBound,            -- P.M68730, line 32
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
