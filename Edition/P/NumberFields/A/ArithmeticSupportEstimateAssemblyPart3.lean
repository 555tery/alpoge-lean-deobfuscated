/- Reading edition
Combines volume, graph, section degree, and reduction estimates to establish generic fiber
bounds, saturated filtration existence, and weighted control of reduction errors.
-/

import P.NumberFields.G.GenericFiberDegreeAndTranslationEstimates
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart3
import P.NumberFields.C.ComapDegreeFromVolumeAndGraphBoundsPart3
import P.NumberFields.S.SupportDegreesAndFiberReduction
import P.NumberFields.S.SectionDegreeFromCoefficientHeightPart3
import P.NumberFields.S.SectionDimensionDefectsUnderReductionPart3
import P.NumberFields.T.TowerExcessResidueSumsCopy
import P.NumberFields.A.AugmentedMatrixVolumeDegreeEstimate
import P.NumberFields.F.FrobeniusLiftCompatibilityMirror
import P.NumberFields.V.VolumeAxiomReductionsCombined
import P.NumberFields.V.VolumeBoundsProjectionAndLeftInv

namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates

theorem matrix_volume_degree_bound : MatrixMapDegreeBound :=
  volume_degree_bound_of_matrix_bounds (VolumeAxioms.volume_mul_of_local_mul (VolumeAxioms.local_defect_mul_of_lift
      VolumeAxioms.frobeniusLift_compat)) (VolumeAxioms.volume_bound_of_left_inv VolumeAxioms.deg_bot_top_zero)
    (VolumeAxioms.volume_proj_bound VolumeAxioms.deg_bot_top_zero)
    (VolumeAxioms.volume_smul_of_axioms (VolumeAxioms.local_defect_smul_of_lift VolumeAxioms.frobeniusLift_compat)
        (VolumeAxioms.local_defect_split_of_lift VolumeAxioms.frobeniusLift_compat) VolumeAxioms.deg_bot_top_zero)
    (VolumeAxioms.volume_congr_of_local_congr (VolumeAxioms.local_defect_congr_of_lift VolumeAxioms.frobeniusLift_compat))

theorem section_degree_with_defects_bound : SectionDegreeWithDefectsLowerBound :=
    section_degree_bound_of_comap_lam (comap_degree_bound_of_volume_graph matrix_volume_degree_bound
    evaluation_graph_degree_bound) deg_lam_eq_sum_neg_degree

theorem section_degree_lower_bound : TowerAuxiliary.SectionDegreeLowerBound :=
    TowerAuxiliary.section_degree_bound_of_empty_primes section_degree_with_defects_bound

theorem exists_saturated_filtration : IntegralSupportDataExist := exists_integral_support_data

theorem generic_fiber_degree_bound : HeightSumEstimate :=
  box_estimates_of_component_bounds generic_fiber_finite_integer_step generic_fiber_degree_sum degree_fin_zero_eq_zero
      translated_evaluation_degree_bound sym_pow_translation_degree_bound section_degree_with_defects_bound

theorem weighted_fiber_reduction_error_bound : TowerExcessBound :=
  tower_excess_bound_assembly reduction_exists_and_cast_injective section_dimension_defect_bound
      generic_fiber_reduction_dist_sq_bound perfect_filtration_eq_reduced_fiber section_degree_with_defects_bound

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
