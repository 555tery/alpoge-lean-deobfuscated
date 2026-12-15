/- Reading edition
Combines the tangent dimension bound, shear value and coefficient height bounds, and
auxiliary estimates to assemble the plane-curve bound implication.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions
import P.Arithmetic.T.TangentSpaceDimensionBound
import P.Arithmetic.T.TangentCrossProductGradientPlaneCurve
import P.Arithmetic.S.ShearFamilyHomogeneityAndNoCommonZero
import P.Arithmetic.S.ShearValueMinorIdentity
import P.Arithmetic.S.ShearCoefficientHeightBound
import P.Arithmetic.P.PlaneCurveBoundAssembly

namespace ArithmeticCore.WeightedCopyFamily

open ProjectiveLineIndex

theorem assemble_plane_curve_bound : planeCurveBoundFromImageBound := fun h =>
  plane_curve_bound_holds h tangent_dim_le_one_holds tangent_cross_product_gradient shear_family_no_common_zero shear_value_height_bound_holds shear_coeff_height_bound_holds

end ArithmeticCore.WeightedCopyFamily
