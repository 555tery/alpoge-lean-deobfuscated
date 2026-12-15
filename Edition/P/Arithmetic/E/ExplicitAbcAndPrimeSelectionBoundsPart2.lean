/- Reading edition
Combines local estimates, lifting results and polynomial elimination to establish explicit
abc inequalities, a triple logarithm companion bound and uniform prime selection.
-/

import P.PrimeSelection.U.UniformPrimeSelectionConsequencesPart2
import P.PrimeSelection.A.AuxiliaryHeightEstimateAssemblyPart2
import P.PrimeSelection.H.HeightConductorTowerComparisonPart2
import P.Arithmetic.L.LiftFamilyFromPreliminaryEstimates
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
open AbcCriteria in
theorem PrimeBounds.abc_and_gap : StatementData.RationalAbcInequality ∧ StatementData.AbcLogarithmicGap :=
  PrimeBounds.combine_abc_estimates @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts
    (radical_bound_of_uniform_selection dyadic_balance admissible_parameters (certificate_of_auxiliary_and_elimination
        AuxiliaryPolynomials.auxiliary_polynomial PolynomialElimination.elim)
      (contradiction_reduction polynomial_bounds (point_and_weights_reduction power_factorization_log_bound)
        (second_stage_reduction weight_transfer_spec (first_stage_implication weight_transfer_spec
            (factor_membership_step coordinate_substitution_spec substitution_weight_bounds)))))
    size_bound2 threshold_reduction2 log_gap_reduction

theorem PrimeBounds.uniform_selection : AbcCriteria.IsUniformBound PrimeSelectionBound
    (PrimeBounds.enlargeGrowth PrimeBounds.explicitGrowth) :=
  PrimeBounds.uniform_prime_selection_bound @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts

theorem rational_abc : StatementData.RationalAbcInequality := PrimeBounds.abc_and_gap.1

theorem logarithmic_gap : StatementData.AbcLogarithmicGap := PrimeBounds.abc_and_gap.2

theorem explicit_number_field_abc : StatementData.NumberFieldAbcDoubleTower :=
  PrimeBounds.number_field_abc_of_coefficient_bound @PrimeBounds.local_estimate @E.PrimeLifting.provide_lifts
      PrimeBounds.explicit_coefficient_bound

end ArithmeticCore
