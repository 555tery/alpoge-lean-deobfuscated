/- Reading edition
Specializes the natural number inequality at 49 to obtain a primitive radical bound with ε
= 1/50 and derives explicit height and torsion estimates.
-/

import P.Arithmetic.E.ExplicitTowerConstantsPrimitiveRecursive
import P.Consequences.A.AbcBoundForIntegerTriples
import P.Consequences.W.WeightedRadicalBoundFromScaledAbc
import P.AdditionalResults.C.ComputableBoundsFromReciprocalInputs
import P.Consequences.E.EllipticPointEstimateAssembly
import P.Consequences.S.SmallMultipleBoundFromHeights
import P.Consequences.D.DuplicationHeightComparison
import P.Consequences.D.DuplicationMapHeightComparison
import P.Consequences.D.DuplicationIteratesAndHeightEstimates
import P.Consequences.D.DuplicationIterateDeterminantUpperBound
import P.Consequences.C.CanonicalHeightPointCountCorollary
import P.Consequences.C.ComputabilityOfAuxiliaryConstants
import P.Consequences.D.DiscriminantTermHeightComparison
import P.Consequences.N.NontorsionHeightFromLocalEstimates
import P.Consequences.C.CanonicalHeightLowerBoundTransfer
import P.Consequences.C.CanonicalHeightLowerBoundAssemblyPart2
import P.Consequences.D.DiscriminantPrimeLogSumReduction
import P.Consequences.C.CountingPointsOfBoundedNaiveHeight
import P.Consequences.S.ShortWeierstrassModelReduction
import P.Consequences.T.TorsionCountByDuplicationCollisions
import P.Consequences.D.DiscriminantScalingTorsionBound
import P.Consequences.U.UniformTorsionOrderFromHeightBounds

namespace ArithmeticCore.Effective.RadicalHeightAndTorsion

open StatementData ArithmeticResults

theorem primitive_radical_of_natural_bound {K : ℕ} (hK : AbcInequalityAt (1 / (((49 : ℕ) : ℝ) + 1)) K) :
    PrimitiveRadicalPowerBound (1 / 50) K := by
  have hBase4 : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · have := hK 1 1 2 one_pos one_pos (by simp) rfl
      norm_num at this
    · exact_mod_cast h
  rw [show (1 : ℝ) / (((49 : ℕ) : ℝ) + 1) = 1 / 50 by norm_num] at hK
  exact gcd_scaled_abc_implies_radical_bound _ _ (by norm_num) (by norm_num) hBase4 (abc_bound_implies_gcd_scaled_bound _ _ hK)

theorem primitive_radical_bound_one_fiftieth : PrimitiveRadicalPowerBound (1 / 50) (ExplicitConstantsForm2.importedIntegerConstant 49) :=
  primitive_radical_of_natural_bound (ExplicitConstantsForm2.natural_inequality_holds 49)

theorem explicit_local_height_bound :
    LargeHeightLowerBound (1 / (sumBound : ℝ)) (scaledPairBound (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  height_bound_of_local_estimates _ canonicalHeight_properties.2.1
    (derive_uniform_point_estimate dup_map_lower_bound duplication_det_upper_bound_of_inputs height_bound_of_duplication_estimates)
    local_point_properties.2.1 local_point_properties.2.2 (log_bound_of_weighted_radical_bound _ primitive_radical_bound_one_fiftieth)

theorem explicit_canonical_height_lower_bound : CanonicalHeightLowerBound (heightConstant
    (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  point_bound_of_height_count dup_map_lower_bound canonical_naive_height_diff_bound duplication_det_upper_bound_of_inputs
    height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound height_bound_of_local_estimates card_le_of_naive_height_le
    small_multiple_bound_of_heights canonical_height_lower_bound_assembly _ primitive_radical_bound_one_fiftieth

theorem canonical_height_bound_consequence : DiscriminantHeightLowerBound (discHeightConstant
    (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  discr_bound_of_coefficient_bound _ explicit_canonical_height_lower_bound

theorem canonical_height_comparison_bound : MinimalModelHeightLowerBound (minimalModelConstant
    (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  canonical_height_lower_bound_minimal _ explicit_canonical_height_lower_bound
    (short_weierstrass_reduction_bound minimal_model_common_scale_bound exists_rational_point_equiv_affine_x) canonicalHeight_properties
    affine_log_height_difference_bounded

theorem explicit_torsion_order_bound : TorsionOrderBound (torsionOrderConstant (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  reduced_bound_of_local_point_count dup_map_lower_bound canonical_naive_height_diff_bound duplication_det_upper_bound_of_inputs
    height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound card_le_of_naive_height_le
    uniform_torsion_order_bound torsion_order_bound_of_minimal _ primitive_radical_bound_one_fiftieth

theorem explicit_torsion_count_bound : TorsionCardBound (torsionCardConstant (ExplicitConstantsForm2.importedIntegerConstant 49)) :=
  explicit_bound_of_reduced_count dup_map_lower_bound canonical_naive_height_diff_bound duplication_det_upper_bound_of_inputs
    height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound card_le_of_naive_height_le
    uniform_torsion_order_bound torsion_order_bound_of_minimal torsion_count_of_order_bound _ primitive_radical_bound_one_fiftieth

theorem combined_height_and_torsion_bound :
    GroupPointCountBound (pointCountConstant (ExplicitConstantsForm2.importedIntegerConstant 49)
        (ReciprocalBoundConsequences.specializedUnitBound ExplicitConstantsForm2.abcVariantConstant)) :=
  combined_point_bound_of_estimates dup_map_lower_bound canonical_naive_height_diff_bound duplication_det_upper_bound_of_inputs
    height_bound_of_duplication_estimates log_bound_of_weighted_radical_bound height_bound_of_local_estimates card_le_of_naive_height_le
    small_multiple_bound_of_heights canonical_height_lower_bound_assembly uniform_torsion_order_bound
    torsion_order_bound_of_minimal torsion_count_of_order_bound point_count_bound_of_height_bounds _ _
        primitive_radical_bound_one_fiftieth
    (ReciprocalBoundConsequences.specialized_unit_bound_valid ExplicitConstantsForm2.abc_variant_holds)

end ArithmeticCore.Effective.RadicalHeightAndTorsion
