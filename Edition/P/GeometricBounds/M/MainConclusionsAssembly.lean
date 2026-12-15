/- Reading edition
Assembles non-divisibility of the different ideal from local trace and uniformizer lemmas,
then combines all discriminant, height, reduction and separation results into the main
conclusions from point bounds.
-/

import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.U.UniformAbcToThueBound

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

theorem not_dvd_different_of_not_mem : AbelianHeights2.notDvdDifferentOfNotMem :=
  AbelianHeights2.different_exponent_bound AbelianHeights2.trace_congruence_local
      AbelianHeights2.trace_divisible_of_different AbelianHeights2.comap_pow_le_under_pow
    AbelianHeights2.exists_local_uniformizer_elem

theorem main_conclusions_of_point_bounds (points : PointBounds2) : MainConclusions :=
  main_conclusions_of_reductions not_dvd_different_of_not_mem discr_root_formula height_base_change
      finite_place_facts discriminant_ramification_bound good_reduction_reduction
    unramified_of_integral_roots difference_height_bound integer_estimate_reduction nonarch_bound_reduction
        complex_bound_reduction radical_and_size_estimates
    root_separation_upper_bound monic_separation_reduction transform_reduction roth_type_lower_bound
        root_pair_product_bound binary_radical_reduction binary_form_reduction_of_discr_root_formula
        uniform_abc_implies_thue_bound
    points

end ArithmeticCore.MilnorWood2.ArithmeticModel
