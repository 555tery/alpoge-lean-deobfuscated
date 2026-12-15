/- Reading edition
Proves computability of the height-six tower constant and combines polynomial, arithmetic
and projective estimates to obtain all five counting bounds.
-/

import P.ExplicitBounds.R.RegularSystemVariableElimination
import P.ExplicitBounds.R.RegularSystemTorusEmbedding
import P.ExplicitBounds.P.ProjectiveLevelsFromLocalMinorBounds
import P.ExplicitBounds.R.RationalPolynomialEvaluationHeight
import P.ExplicitBounds.A.AuxiliarySystemHeightAssembly
import P.ExplicitBounds.I.IteratedEliminationParameterBounds
import P.ExplicitBounds.S.ShiftedPolynomialLogDerivatives
import P.ExplicitBounds.A.AvoidingSmallRelationsOnRationalGrids
import P.ExplicitBounds.R.RigidClusterColorSeparation
import P.ExplicitBounds.R.RelativePolynomialEvaluationCells
import P.ExplicitBounds.S.SmallRelationsInRigidClusters
import P.ExplicitBounds.C.CountingRigidIntegerPointsByCells
import P.ExplicitBounds.E.ExplicitRootProductCoefficientBounds
import P.ExplicitBounds.P.PolynomialRootDerivativeControl
import P.ExplicitBounds.U.UniformLinearFormDerivativeControl
import P.ExplicitBounds.C.CoordinateDifferenceLocalEstimates
import P.ExplicitBounds.M.MinimalPolynomialCoefficientRigidity
import P.ExplicitBounds.M.MinimalElementCountFromRigidPoints
import P.ExplicitBounds.C.CoreFieldCountTowerEstimate
import P.ExplicitBounds.U.UniformFieldCountTowerBounds
import P.ExplicitBounds.U.UnramifiedRadicalIntegrality
import P.ExplicitBounds.P.PlaceIntegralityTransfer
import P.ExplicitBounds.L.LinearFormPolynomialBound
import P.ExplicitBounds.D.DualNumberRootCoefficientVariation
import P.ExplicitBounds.S.SimultaneousLinearFormLowerBounds
import P.ExplicitBounds.S.SegmentValuationBound
import P.ExplicitBounds.M.MinimalPolynomialRigidityViaRootBounds
import P.ExplicitBounds.D.DualNumberLinearProductEstimates
import P.ExplicitBounds.G.GenericMonicPolynomialRoots
import P.ExplicitBounds.S.ShiftChainSeparationBound
import P.ExplicitBounds.S.ShiftChainSeparationEstimate
import P.ExplicitBounds.R.RootVariationInterpolation
import P.ExplicitBounds.D.DistinctMinimalPolynomialRoots
import P.ExplicitBounds.N.NonarchimedeanInterpolationBounds
import P.ExplicitBounds.A.ArchimedeanAndPadicShiftChains
import P.ExplicitBounds.C.ComputableFieldCountsToEpsilonBounds
import P.ExplicitBounds.R.RationalLatticeMinorEstimates
import P.ExplicitBounds.D.DiscriminantBoundedFieldGenerators
import P.ExplicitBounds.I.IntegralMinimalPolynomialHeightBounds
import P.ExplicitBounds.C.ColoredRationalPairsFromMinorBounds
import P.ExplicitBounds.R.RationalProductFormulaProof
import P.ExplicitBounds.F.FinitePlaceRestrictionAndDiscriminant
import P.ExplicitBounds.R.RationalFinitePlaceEquivalence

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

def sixfoldTowerBound (g : ℕ) : ℕ := StatementData.expTower 6 ((g + 2) ^ 27)

theorem tower_primrec2 (h : ℕ) : Primrec (StatementData.expTower h) := by
  induction h with
  | zero => exact Primrec.id
  | succ h ih => exact UniformCountConsequences.primrec_nat_pow.comp (Primrec.const 2) ih

theorem towerConst_computable : Computable sixfoldTowerBound :=
  ((tower_primrec2 6).comp (UniformCountConsequences.primrec_nat_pow.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 27))).to_comp

theorem projective_level_mono : ProjectiveEstimates.LevelBounds.restrictionInheritsBound := by
  rintro σ ι ι' _ _ f x V G G' hG ⟨S, o, o', h₀, h₁, h₂⟩
  refine ⟨S, o, o', h₀, hG.trans h₁, fun C hC => ⟨fun q hq => (h₂ C hC).1 q fun a => ?_,
    fun h => (h₂ C hC).2 fun a l => h a (f l)⟩⟩
  obtain ⟨c, hc, hl⟩ := hq a
  exact ⟨c, hc, fun l => hl (f l)⟩

open Interpolation in
theorem bounds_of_polynomial_bound_properties (hPolynomialBoundLaws : PolynomialBoundProperties) : CountingPrerequisites :=
  ⟨hPolynomialBoundLaws, RationalHeights.ArithmeticFoundations.rational_finite_place_equivalence, RationalHeights.Elimination3.finite_place_discriminant_bounds,
    FieldCounting.integrality_transfer_holds, FieldCounting.radical_integral_of_discr_holds,
    CountingFieldsBounds2.exists_discriminant_bound_generators, CountingFieldsBounds2.minpoly_integral_coeff_bound,
    CountingFieldsBounds2.colored_pair_of_local_minor_bound RationalHeights.ArithmeticFoundations.rational_finite_place_equivalence RationalHeights.RationalPlaces.rational_places_facts_holds
      CountingFieldsBounds2.rational_lattice_minor_estimate,
    ⟨shift_chain_conditions, generic_root_bound_holds, auxiliary_identities, dual_number_product_estimate,
        separation_of_shift_chain, exists_simultaneous_weights,
      weight_lower_bound_holds, root_variation_interpolation, exists_distinct_minpoly_roots, root_product_elimination,
          linear_form_bound_holds, separation_bound_holds,
      segment_valuation_holds, minpoly_rigidity_of_growth⟩,
    projective_level_mono⟩

theorem auxiliary_parameter_estimates : AuxiliaryEstimates3 :=
  ⟨relation_or_regular_elimination, regular_system_torus_embedding, projective_level_reduction,
      logHeight_aeval_uniform_bound, auxiliary_system_bound_of_components, iterated_elimination_bound,
      shifted_family_bound_of_components,
    small_relation_avoidance, rigid_cluster_coloring, relative_evaluation_cells, cluster_relation_reduction,
        rigid_point_count_reduction, root_product_coefficient_reduction,
    derivative_control_reduction, linear_form_control_reduction, pair_estimate_of_components, minpoly_rigidity_reduction,
        minimal_element_count_reduction,
    core_tower_bound_of_components, all_counts_of_core_tower_bound⟩

theorem frame_dichotomy_of_level_bound (hProjectiveLevelBounds : ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    RelationOrIndependentFrame :=
  iterated_elimination_bound relation_or_regular_elimination (auxiliary_system_bound_of_components regular_system_torus_embedding
    (projective_level_reduction RationalHeights.ArithmeticFoundations.rational_finite_place_equivalence)
        projective_level_mono logHeight_aeval_uniform_bound hProjectiveLevelBounds)

theorem all_counts_with_towerConst (hPolynomialBoundLaws : PolynomialBoundProperties) (hProjectiveLevelBounds :
    ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    CountingFieldsBounds2.UniformFieldAndTorsionBounds sixfoldTowerBound :=
  all_tower_counts_of_ingredients (bounds_of_polynomial_bound_properties hPolynomialBoundLaws)
      auxiliary_parameter_estimates hProjectiveLevelBounds

end ArithBounds.CountingFieldsBounds2.TowerConstants2
