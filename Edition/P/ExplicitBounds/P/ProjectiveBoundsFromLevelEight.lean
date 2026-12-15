/- Reading edition
Combines model, filtration, auxiliary and tensor estimates with point and formula bounds
to establish the projective conclusion at every level from eight onward.
-/

import P.ExplicitBounds.E.EffectivePointModelLevelAssembly
import P.ExplicitBounds.E.EffectivePointModelRequirements
import P.Vojta.D.DiophantineHeightBoundStatements
import P.ExplicitBounds.D.DiophantineHeightStatements
import P.AdditionalResults.T.TowerBoundAbcStatements
import P.ExplicitBounds.P.ProjectiveLevelAndSharpBoundAssembly

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta

theorem projective_bound_le_discr_factor (additionLawsExistIff : GrowthProperties) (a : ℕ) {i j : ℕ} (h :
    i ≤ j) (b : ℕ) : importedProjectiveLevelBound a i b ≤
    importedProjectiveLevelBound a j b :=
  ((additionLawsExistIff a).2.2 _ (additionLawsExistIff a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem projective_bounds_of_level_ge_eight (s : ProjectiveEstimates.LevelBounds.ProofComponents) (span :
    WittChartReduction.filtrationLawsStatement)
    (bounded : PolynomialBoundProperties) (additionLawsExistIff : GrowthProperties)
    (aux : weightedAuxiliaryPolynomialExistence) (hIntermediate7 : genericRelationPerturbationLifting) (tensor :
        adaptedBasisAuxiliaryFormula)
    (point : ∀ a, HoldsAbove (importedProjectiveLevelBound a 4) (EffectivePointModel a))
    (formula : ∀ a, HoldsAbove (importedProjectiveLevelBound a 7) (laurentFrameHeightRelation a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : tangentSystemHeightRelation a (importedProjectiveLevelBound a i) :=
  ProjectiveEstimates.LevelBounds.holdsAbove_of_components s span bounded additionLawsExistIff aux hIntermediate7 tensor
      (point a _ (projective_bound_le_discr_factor additionLawsExistIff a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (projective_bound_le_discr_factor additionLawsExistIff a hi)

end ArithBounds.ProjectiveEstimates.OrderedLevels
