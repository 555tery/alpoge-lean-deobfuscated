/- Reading edition
Derives convergence of positive squarefree gap moments from consecutive product radical
bounds and proves the convergence modulus computable when the input constants are
computable.
-/

module
public import P.Arithmetic.S.SquarefreeGapMomentConvergenceAssembly
public import P.Arithmetic.L.LargePrimeSquaresInNonsquarefreeRuns
public import P.Arithmetic.S.SquarefreeSquareDivisorRadicalBound
public import P.Arithmetic.D.DenseSubsetIntervalBlock
public import P.Arithmetic.S.SmallProductSubsetSelection
public import P.Arithmetic.N.NonsquarefreeRunLengthBound
public import P.Arithmetic.S.SimultaneousPrimeSquareCongruenceCount
public import P.Arithmetic.F.FiniteReciprocalSquareTailBound
public import P.Arithmetic.N.NextSquarefreeGapCharacterization
public import P.Arithmetic.L.LargePrimeSquareShiftCount
public import P.Arithmetic.S.SquarefreeGapMomentReindexing
public import P.Arithmetic.N.NonsquarefreeRunStructureProof
public import P.Arithmetic.E.ExplicitSquarefreeIntervalConstants
public import P.Arithmetic.L.LongSquarefreeGapCountingBound
public import P.Arithmetic.P.PeriodicPredicateCounting
public import P.Arithmetic.T.TruncatedSquarefreePatternPeriod
public import P.Arithmetic.S.SquarefreeGapSieveProof
public import P.Arithmetic.S.SquarefreeGapDensityCauchyProof
public import P.Arithmetic.N.NextSquarefreeGapBounds
public import P.Arithmetic.G.GapMomentSplitProof
public import P.Arithmetic.S.SquarefreeGapMomentTail
public import P.Arithmetic.S.SquarefreeGapMomentCauchyEstimate
public import P.Arithmetic.Q.QuantitativeRealCauchyLimit
public import P.Arithmetic.S.SquarefreeGapConstantComputability

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

theorem gap_moment_limit_of_radical_bound {c : ℕ → ℕ → ℕ} (hc : ConsecutiveProductRadicalBound2 c) :
    GapMomentLimitExists c :=
  gap_moment_limit_of_aux_bounds hc run_structure_proof large_prime_square_count_in_run mul_radical_le_of_sq_dvd
    exists_dense_interval_block exists_subset_prod_pow_four_le interval_bound_of_prime_sq_estimates
        nonsquarefree_run_length_lt_start2 ncard_prime_sq_shifts_le_real sum_inv_sq_tail_le_two_div
    long_gap_count_of_interval_bound periodic_counting_estimate_proof truncated_pattern_factorial_sq_period
        sieve_approx_proof next_squarefree_gap_eq_iff
    large_prime_sq_shift_count_le gap_density_cauchy_proof gap_bounds_of_squarefree_free_length
        squarefree_gap_moment_eq_sum gap_moment_split_proof gap_moment_tail_of_gap_count
    gap_moment_cauchy_of_split_bounds exists_limit_of_cauchy_modulus

theorem gap_moment_modulus_computable {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable₂ (gapMomentConstant c) :=
  computable_gap_moment_constant c hc

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
