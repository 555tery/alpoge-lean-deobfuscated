/- Reading edition
Defines a proposition bundling Ackermann component bounds, combined explicit bounds,
bounded coordinates, a two-variety statement, counting and height bounds, and explicit
constants.
-/

import P.SpecialPoints.F.FirstEffectiveCompanionStatement
import P.SpecialPoints.I.IntersectionCountingAndHeightBounds

structure PureShimuraBounds2.J.ExplicitBoundsAndTwoVarietyInputs : Prop where
  combine_period_coordinate_bounds : PureShimuraBounds2.AckermannComponentBoundsForm
  mainStatement2 : PureShimuraBounds2.CombinedExplicitBoundsForm
  auxiliary_statement : PureShimuraBounds2.BoundedCoordinatesExist
  twoVarietyResultProof : PureShimuraBounds2.importedTwoVarietyStatement
  closing_condition : PureShimuraBounds2.CountingAndHeightBounds
  explicit_constants_form : PureShimuraBounds2.UniformPointCoordinateBounds
