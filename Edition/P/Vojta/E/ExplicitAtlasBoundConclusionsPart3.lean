/- Reading edition
Combines tangent minor estimates and atlas arithmetic inputs to derive explicit bounds and
the bounded degree local height, proximity, and truncated counting conclusions.
-/

import P.Vojta.A.AtlasAndTranscendenceBasisAssemblyPart3
import P.Vojta.S.ScaledEmbeddingGrowthDichotomyPart3
import P.Vojta.Q.QuantitativeAtlasInputsConstructionPart3
import P.Vojta.T.TangentMinorLocalToGlobalBounds
import P.Vojta.R.RationalPolynomialHeightBound
import P.Vojta.L.LocalRealizabilityUnderGermTransport
import P.Vojta.N.NonexceptionalLiftConstructionPart2
import P.Vojta.R.RowDenominatorPlaceBounds
import P.Vojta.T.TriangularEliminationOfTangentSystemsPart2
import P.Vojta.S.SpecializationDenominatorAssembly
import P.Vojta.E.ExceptionalOrPlaceSumBoundAssemblyPart2
import P.Vojta.E.ExceptionalBoundsByDepthIteration
import P.Vojta.S.SpecializedTangentPlaceSumBound
import P.Vojta.R.RankDescentTowerEstimatePart2
import P.Vojta.T.TangentMinorBoundByCoordinateRestriction
import P.Vojta.E.ExceptionalTangentCaseSplitPart2
import P.Vojta.U.UnitEquationTowerHeightBound
import P.Vojta.L.LogJacobianDeterminantTransferPart2
import P.Vojta.I.IntegralElementsInGermLocalRingsPart2
import P.Vojta.C.CountingBoundedAlgebraicElements
import P.Vojta.D.DualBasisDerivationWeightBounds
import P.Vojta.P.PlaceBoundsForPolynomialRootsPart2
import P.Vojta.L.LocalPlaceBoundsFromConstraintReductionPart2
import P.Vojta.L.LocalLogJacobianWitnessConstructionPart2
import P.Vojta.G.GermParameterHeightBoundsPart2
import P.Vojta.V.VarietyPointLocalRealization
import P.Vojta.A.AtlasValuationIntegralityLemmas
import P.Vojta.A.AtlasFrameTransferAssemblyPart2
import P.Vojta.A.AtlasPlaceBoundsFromGenusGrowth
import P.Vojta.T.TowerBoundsForAtlasHeightErrors

namespace ArithmeticCore.V.AtlasAssembly
open ArithmeticCore.Complete2 (boundedDegreeLocalHeightBound boundedDegreeProximityBound boundedDegreeTruncatedCountBound)

theorem tangent_minor_assembly_inputs : TangentMinorAssemblyInputs :=
  ⟨coordinate_relation_or_point_bound, assemble_tangent_minor_place_sum, logHeight_aeval_rat_le, locally_realizable_of_surjective,
    nonexceptional_lift_exists, row_denominator_bound, triangular_elimination_exists, assemble_specialization_denominator,
        exceptional_or_place_sum_bound, assemble_iterated_exceptional_bound, place_sum_linear_bound,
        tower_bound_of_rank_descent_growth,
    assemble_final_tangent_minor_bound, exceptional_case_split_assembly, unit_equation_height_bound⟩

theorem atlas_arithmetic_assembly_inputs : AtlasArithmeticAssemblyInputs :=
  ⟨transfer_log_jacobian_estimates, germ_local_membership_of_integrality, alg_of_size_finite_card_le2,
      dual_basis_iterated_weight_bound, assemble_constraint_reduction, local_place_bounds_of_reduction,
      assemble_log_jacobian_witness,
    assemble_parameter_height_bound, variety_point_local_realization, atlas_local_integrality,
        assemble_atlas_frame_transfer, assemble_genus_place_bound, assemble_atlas_tower_bounds⟩

theorem explicit_tangent_minor_estimate : ExplicitTangentMinorEstimate :=
    assemble_explicit_tangent_minor jump_iterate_property bounded_parameter_data tangent_minor_assembly_inputs

theorem explicit_tangent_and_radical_bounds : ExplicitTangentAndRadicalBounds :=
    assemble_tangent_and_radical_bounds jump_iterate_property bounded_parameter_data tangent_minor_assembly_inputs

theorem explicit_atlas_place_bound : ExplicitAtlasPlaceBound :=
    (assemble_explicit_atlas_bounds jump_iterate_property bounded_parameter_data absolute_value_and_basis_data
    atlas_arithmetic_assembly_inputs explicit_tangent_minor_estimate).1

theorem explicit_atlas_and_small_point_bounds : positivity_explicit2 :=
    (assemble_explicit_atlas_bounds jump_iterate_property bounded_parameter_data absolute_value_and_basis_data
    atlas_arithmetic_assembly_inputs explicit_tangent_minor_estimate).2

theorem bounded_degree_height_conclusions : boundedDegreeLocalHeightBound ∧ boundedDegreeProximityBound ∧
    boundedDegreeTruncatedCountBound := three_conclusions_of_atlas_data explicit_atlas_and_small_point_bounds

end ArithmeticCore.V.AtlasAssembly
