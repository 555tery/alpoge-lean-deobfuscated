/- Reading edition
Assembles closure, slope, regularity and right invertibility results into the field
arithmetic hypotheses used by subsequent curve arguments.
-/

import P.GeometricBounds.P.PoleBoundedDimensionLowerBound
import P.GeometricBounds.F.FunctionFieldClosureProperties
import P.GeometricBounds.R.ReductionDimensionBound
import P.GeometricBounds.I.IntegralResidueLift
import P.GeometricBounds.R.RegularReductionAssembly
import P.Curves.C.CurveArithmeticDependencyAssembly

namespace ArithmeticCore.SmoothCurveData
open MilnorWood2.Field

theorem field_arithmetic_inputs : FieldArithmeticInputs := ⟨integral_closure_properties,
    PoleBoundedDimension.pole_bounded_finrank_bounds integral_closure_properties, regular_reduction,
  integral_lifts_of_dimension_preservation integral_closure_properties regular_reduction
      (MilnorWood2.Field.reduction_dimension_of_scaled_periods integral_closure_properties regular_reduction)⟩

end ArithmeticCore.SmoothCurveData
