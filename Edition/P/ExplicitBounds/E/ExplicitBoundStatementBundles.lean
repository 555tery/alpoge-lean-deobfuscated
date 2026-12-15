/- Reading edition
Assembles the general estimates for modular and filtration approximations into one
conjunction and the two estimates under scale hypotheses into another.
-/

import P.ExplicitBounds.M.ModularApproximationExistence
import P.ExplicitBounds.F.FiltrationReductionEstimates
import P.ExplicitBounds.T.TowerCombinationGeometry
import P.ExplicitBounds.F.FiltrationApproximationTransfer
import P.ExplicitBounds.T.TowerApproximationTransformations
import P.ExplicitBounds.T.TowerApproximationMetricBounds
import P.ExplicitBounds.I.IntegerStepTowerConstruction
import P.ExplicitBounds.E.ExplicitTowerApproximation

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

def generalApproximationStatements : Prop :=
  modApproxOfProductUniform ∧ modApproxLinearUpdate ∧ modApproxMatrixImage ∧ filtrationReductionBounds ∧ towerEntropyBound ∧
      towerMetricIdentities ∧ coeffDistanceSqBound ∧ singleCoordinateTowerApprox ∧ weightedTowerApprox ∧
      towerFrameEquivariance ∧
  approxParameterMonotonicity ∧ approxCentering ∧ uniformRenamedApproximation ∧ approxRenaming ∧
      approxFamilyReplacement ∧ approxFiltrationPerturbation ∧
      approxTargetPerturbation ∧ approxSurjectivePullback ∧ approxBoxSum ∧ approxDistanceWitness ∧
  towerApproxCentering ∧ towerApproxZeroExtension ∧ towerApproxLinearUpdate ∧ towerApproxDiagonalScaling ∧
      towerApproxAddition ∧ towerApproxScaling ∧ towerApproxDistanceGramBounds ∧ towerApproxNormMomentBounds ∧
      towerToFrameApproximation ∧ approxCompatibleContraction ∧ towerApproxCenteredGramBound ∧ integerStepRenaming ∧ integerStepNatScaling

theorem general_approximation_statements : generalApproximationStatements :=
  ⟨mod_approx_of_product_uniform, mod_approx_linear_update, mod_approx_matrix_image, filtration_reduction_bounds, tower_entropy_bound,
    tower_metric_identities, coeff_distance_sq_bound, exists_single_coordinate_tower_approx, exists_weighted_tower_approx,
    tower_frame_equivariance, approx_mono, approx_centered, approx_all_renamings, approx_rename, approx_of_family_disagreement,
    approx_of_filtration_dist, approx_of_target_dist, approx_surjective_pullback, approx_box_sum, exists_approx_distance_witness,
    tower_approx_centered, tower_approx_extend_zero, tower_approx_linear_update_both_ways, tower_approx_diagonal_scaling,
    tower_approx_add, tower_approx_smul, tower_approx_dist_gram_bounds, tower_approx_norm_moment_bounds,
    frame_approx_of_tower_approx, approx_map_contraction, tower_approx_centered_gram_bound, integer_step_rename_degree,
        integer_step_nat_smul_degree⟩

def scaleApproximationStatements : Prop :=
  scaleModApproxExistence ∧ boundedTowerApproximation

theorem scale_approximation_statements : scaleApproximationStatements :=
  ⟨scale_mod_approx_existence, bounded_tower_approximation⟩

end ArithBounds.TowerApproximation2
