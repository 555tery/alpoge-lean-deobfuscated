/- Reading edition
Shows that a single iterated growth lift transfers two auxiliary families of estimates to
their corresponding height bounds.
-/

module
public import P.Consequences.E.ExceptionalCoordinateReductionPart2
public import P.Consequences.D.DenseNonexceptionalTupleSelectionPart2
public import P.Consequences.R.RegularSystemBlockConstruction
public import P.Consequences.R.RegularSystemsAndDenseHeightBounds
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticResults.RelativeHeightBounds
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7

theorem height_bound_implications_of_lift {G G' : ℕ → ℕ} (h : IteratedLift 1 G G') :
    ((TangentMinorHeightBound G fun g d => G (g + d)) → UnrestrictedDenseHeightBound G') ∧ (DegreeBoundStatement G G → BoundedDegreeDenseHeightBound G') :=
  derive_dense_height_bound growth_closure_properties_hold regular_system_step_of_exceptional exists_nonexceptional_tuple_of_dense combine_regular_system_blocks G G' h

end ArithmeticResults.RelativeHeightBounds
