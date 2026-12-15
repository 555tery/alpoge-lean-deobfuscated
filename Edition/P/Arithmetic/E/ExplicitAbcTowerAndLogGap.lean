/- Reading edition
Combines prime selection, polynomial elimination and radical estimates to obtain explicit
abc bounds with tower parameter 36 and a corresponding logarithmic gap estimate.
-/

import P.PolynomialCriteria.U.UniformPrimeSelectionAndExplicitBounds
import P.PolynomialCriteria.R.RadicalThresholdToTowerInequality
import P.PolynomialCriteria.W.WittSubstitutionWeightEstimates
import P.PolynomialCriteria.T.TowerCutoffsToLogGap
import P.PolynomialCriteria.W.WittSingleCoordinateFactorMembership
import P.PolynomialCriteria.C.CoprimePowerFactorizationWithRadicalBound
import P.PolynomialCriteria.D.DyadicHarmonicBalanceEstimates
import P.PolynomialCriteria.A.AuxiliaryPolynomialCertificateExtraction
import P.PolynomialCriteria.U.UniformSelectionRadicalBounds
import P.PolynomialCriteria.P.PrimeSelectionParameterAdmissibility
import P.PolynomialCriteria.W.WittMembershipRadicalContradiction
import P.PolynomialCriteria.W.WittJetCoordinateSubstitution
import P.PolynomialCriteria.P.PrimeSelectionInstanceSizeEstimate
import P.PolynomialCriteria.S.SecondStageFrobeniusMembership
import P.PolynomialCriteria.W.WittEmbeddingWeightTransfer
import P.PolynomialCriteria.C.CoprimeTriplePointAndWeightConstruction
import P.PolynomialCriteria.R.RelationAndStagePolynomialBounds
import P.PolynomialCriteria.F.FirstStageWeightedCertificateMembership

namespace ArithmeticCore
open AbcCriteria

theorem AbcCriteria.log_radical_above_enlarged_cutoff (j : ℕ) (hj : 2 ≤ j) : LogRadicalLowerBoundAboveCutoff j
    (cutoffAt enlargeGrowth j) :=
  radical_bound_of_uniform_selection dyadic_balance admissible_parameters (certificate_of_auxiliary_and_elimination
      AuxiliaryPolynomials.auxiliary_polynomial PolynomialElimination.elim)
    (contradiction_reduction polynomial_bounds (point_and_weights_reduction power_factorization_log_bound)
      (second_stage_reduction weight_transfer_spec (first_stage_implication weight_transfer_spec
          (factor_membership_step coordinate_substitution_spec substitution_weight_bounds))))
    _ uniform_prime_selection_bound j hj

theorem abc_triple_tower_thirty_six : StatementData.AbcTripleTowerThirtySix :=
    (explicit_bounds_of_radical_cutoffs log_radical_above_enlarged_cutoff size_bound2 threshold_reduction2
    log_gap_reduction).1

theorem abc_triple_log_gap_thirty_six : StatementData.AbcTripleLogGapThirtySix :=
    (explicit_bounds_of_radical_cutoffs log_radical_above_enlarged_cutoff size_bound2 threshold_reduction2
    log_gap_reduction).2

end ArithmeticCore
