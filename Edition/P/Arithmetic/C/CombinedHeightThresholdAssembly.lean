/- Reading edition
Combines four parameterized height and reduction bound hypotheses to prove the aggregated
height threshold statement for the composite constant builder.
-/

import P.Arithmetic.B.BivariateAdjoinRootNormBaseChange
import P.Arithmetic.B.BivariateHouseNormEstimates
import P.Arithmetic.R.RankPreservationOutsideExceptionalPrimes
import P.Arithmetic.C.ConstantsOfTheCurveDerivation
import P.Arithmetic.W.WittSpecializationBoundAssembly
import P.Arithmetic.D.DiscriminantAndHeightBoundAssembly
import P.Arithmetic.H.HomogeneousEvaluationAndReductionBounds
import P.Arithmetic.H.HeightThresholdAndComplexityEstimates
import P.Arithmetic.W.WeightedDegreeOfMonicFactors

namespace ArithmeticCore.D

theorem combined_threshold_of_components {cm countable_algebraicClosure_rat cg ci : ℕ → ℕ → ℕ → ℕ} (hm : IntegralModelReductionStatement cm) (hq : IntegralPointConstructionStatement countable_algebraicClosure_rat)
    (hg : RankPreservingDenominatorStatement → NormMapCommutesStatement → NormCoeffBoundStatement quadBound → DivisorDegreeModPStatement cg) (hi : IrreducibleModPStatement ci) :
    HeightBoundStatement (combinedFactorBound (combinedConst cm countable_algebraicClosure_rat) (combinedHeightConstant cg ci) (eliminationHeightConstant quadBound)) :=
  height_bound_of_components (hm := hm) (hq := hq) (hr := map_bivariate_adjoin_root_norm) (hs := norm_coeff_bound_holds)
    (hDistConeLe := fun hm hq => combine_height_estimates hm hq) (h2 := exists_integer_preserving_rank) (hk := constant_mod_of_curve_derivation)
    (hg := hg) (hw := homogeneous_factor_bounds) (hi := fun _ _ _ _ _ => hi)
    (hCompose4 := fun hg hi => combine_specialization_bounds hg hi) (h4 := height_estimate_of_threshold_bounds _ _ _)
    (hClose4 := fun hr hs => reduction_bound_of_coefficient_bounds hr hs)

end ArithmeticCore.D
