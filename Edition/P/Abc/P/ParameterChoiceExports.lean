/- Reading edition
Reexports the parameter choices, size bounds, dyadic balance, threshold and log gap
reductions used by the auxiliary polynomial method into the abc namespace.
-/

import P.PolynomialCriteria.E.ExplicitPrimeSelectionAndRadicalBounds
import P.Abc.A.AuxiliaryPolynomialExports

namespace ArithBounds.Abc.TwoStageMethod
export ArithmeticCore.AbcCriteria (
  amplificationFactor squareEnvelope depthExponent depth rankParameter scaleParameter degreeParameter ambientDegree size cutoffAt
  UniformBound PrimeSelectionOfNullVanishing DyadicBalance AdmissibleParameters RadicalBoundOfUniformSelection
      SizeBound ThresholdReduction LogGap LogGapReduction)
end ArithBounds.Abc.TwoStageMethod
