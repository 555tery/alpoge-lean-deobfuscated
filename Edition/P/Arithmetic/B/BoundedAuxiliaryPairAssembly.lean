/- Reading edition
Combines weighted degree rules, a rank estimate, congruence closure, and differential
nondivisibility to establish pointwise nonvanishing pairs and bounded representatives with
witnesses.
-/

import P.Arithmetic.W.WeightedBivariateDivisionBounds
import P.Arithmetic.D.DerivativeQuotientRankLowerBound
import P.Arithmetic.N.NondivisiblePairFromRankBound
import P.Arithmetic.P.PairedCongruenceDerivationClosure
import P.Arithmetic.C.CurveDifferentialNondivisibilityPart2
import P.Arithmetic.P.PointwiseNonvanishingFromCongruences
import P.Arithmetic.B.BoundedCongruenceRepresentatives

namespace ArithmeticCore.EffectiveDiophantineBounds

theorem exists_pointwise_nonvanishing_pair : existsPointwiseNonvanishingPair :=
    pointwise_pair_of_differential_bounds D.weighted_degree_arithmetic_bounds (bounded_nondivisible_pair_of_rank
    orthonormalColumnBasis_holds) paired_congruence_closure differential_nondivisibility

theorem bounded_representatives_with_witness : boundedRepresentativesWithWitness :=
    bounded_representatives_of_wt_rules D.weighted_degree_arithmetic_bounds

end ArithmeticCore.EffectiveDiophantineBounds
