/- Reading edition
Combines a nonzero Witt vanishing bound with curve reduction estimates to obtain explicit
height bounds, incorporating additional arithmetic inputs for plane points.
-/

import P.NumberFields.H.HyperellipticIntegralModelHeightControl
import P.NumberFields.E.EliminationHeightConstantEstimates
import P.NumberFields.N.NondegenerateReductionBoundAssembly
import P.NumberFields.D.DegreeSixteenLiftNonvanishingBound
import P.NumberFields.U.UniformCurveHeightByLiftContradiction
import P.NumberFields.C.CurveHeightDiscriminantAssembly
import P.NumberFields.P.PlaneModelCoefficientHeightBounds
import P.NumberFields.A.AuxiliaryPolynomialHeightAssembly
import P.NumberFields.H.HeightRecursionAndDensityReduction
import P.Arithmetic.M.MainBoundAssemblyFromLiftBound
import P.NumberFields.N.NumberFieldHeightRecursionProperties
import P.NumberFields.H.HeightRecursionDiscriminantEstimate

namespace ArithmeticCore.NumberFields
open ArithmeticCore.D

theorem uniform_curve_height_of_vanishing {B : ℕ → ℕ} (hB : nonzeroVanishingBound B) : uniformCurveHeightBound (explicitMainBound B) :=
  uniform_curve_height_reduction _ _ _ _ _ height_recursion_properties integral_model_reduction_root_height_bound
      compatible_torsion_basis_height_elimination nondegenerate_reduction_bound lift_nonvanishing_bound_pow_sixteen
      single_witt_witness hB

theorem factorial_bound_of_vanishing {B : ℕ → ℕ} (hB : nonzeroVanishingBound B) :
    WeightedCurveHeightBoundFamily fun a N _ => 9 * explicitMainBound B a N * (explicitMainBound B a N).factorial :=
  assemble_discriminant_height_bound _ height_recursion_discriminant_bound (uniform_curve_height_of_vanishing hB)

theorem plane_point_height_of_vanishing {B : ℕ → ℕ} (hB : nonzeroVanishingBound B) (hU :
    PlaneModel2.RamifiedPlaceUniformizerRepresentation)
    (hG : PlaneModel2.BoundedAdaptedGeneratorExists) (hC : PlaneModel2.BoundedIntegralGeneratorEquation) (hD :
        PlaneModel2.ShiftedDerivativeNormDenominatorBound)
    (hO : PlaneModel2.DehomogenizedEquationBounds) : planePointHeightBound (planeHeightParameter (explicitMainBound B)) :=
  bound_of_height_recursion_and_density _ height_recursion_properties (auxiliary_bound_of_extension_data
      exists_plane_model_with_height_bounds hU hG hC hD hO)
    (uniform_curve_height_of_vanishing hB)

end ArithmeticCore.NumberFields
