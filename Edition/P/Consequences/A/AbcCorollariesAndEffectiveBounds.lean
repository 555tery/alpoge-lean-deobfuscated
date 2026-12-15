/- Reading edition
Assembles twenty-four classical Diophantine corollaries of the abc conjecture and their
effective fixed-parameter counterparts, including an explicit distance bound from (3/2)^k
to the integers.
-/

module
public import P.Consequences.N.NaturalRadicalCompatibilityProof
public import P.Consequences.N.NaturalRadicalBounds
public import P.Consequences.R.RadicalPowerDivisibilityBound
public import P.Consequences.R.RadicalBoundForSmoothIntegers
public import P.Consequences.M.MonotonicityOfTripleBoundConstant
public import P.Consequences.R.ReciprocalTripleGapBelowOne
public import P.Consequences.P.PolynomialDepressionIdentityProof
public import P.Consequences.F.FactorialMultiplePerfectPowerBound
public import P.Consequences.F.FibonacciLucasSquareRelation
public import P.Consequences.E.ExactPrimeDivisorsOfPowersMinusOne
public import P.Consequences.D.DivisorCountSubpolynomialGrowth
public import P.Consequences.I.IntegerAbcFromNaturalAbc
public import P.Consequences.W.WeightedPowerGapFromIntegerAbc
public import P.Consequences.W.WeightedFullTriplesFromIntegerAbc
public import P.Consequences.R.RadicalAgreementOnTriples
public import P.Consequences.F.FactorialPlusOneSquares
public import P.Consequences.R.RadicalBoundForShiftedFactorialPowers
public import P.Consequences.P.PowerfulPartBoundFromNaturalAbc
public import P.Consequences.C.ConsecutivePowerfulTriples
public import P.Consequences.S.ShiftedPowerBoundFromIntegerAbc
public import P.Consequences.R.RadicalsOfShiftedFactorials
public import P.Consequences.F.FibonacciRadicalBoundFromIntegerAbc
public import P.Consequences.G.GeometricSumBoundFromNaturalAbc
public import P.Consequences.R.RationalPowerGapFromIntegerAbc
public import P.Consequences.E.EqualRadicalBoundFromNaturalAbc
public import P.Consequences.S.SmoothSumBoundFromNaturalAbc
public import P.Consequences.P.PrimePowerSumFromNaturalAbc
public import P.Consequences.T.TwoWayUniformBoundTransfer
public import P.Consequences.C.CubeSquareGapFromWeightedGap
public import P.Consequences.P.PowerDifferenceFinitenessFromGap
public import P.Consequences.P.PerfectPowerGapFromWeightedGap
public import P.Consequences.F.FermatCatalanFromFullTriples
public import P.Consequences.R.ReciprocalExponentsAndFiniteTriples
public import P.Consequences.A.AsymptoticFermatFromFullTriples
public import P.Consequences.B.BoundedRadicalAgreementRuns
public import P.Consequences.F.FactorialPlusOneSquareFiniteness
public import P.Consequences.P.PolynomialFactorialFinitenessFromBounds
public import P.Consequences.P.PrimitiveDivisorDensityFromPowerfulBound
public import P.Consequences.N.NonWieferichCountFromPrimitiveDivisors
public import P.Consequences.P.PowerfulTripleFiniteness
public import P.Consequences.S.ShiftedPowerRadicalGrowth
public import P.Consequences.P.PowerfulShiftedPowersFiniteness
public import P.Consequences.P.PowerfulShiftedFactorialFiniteness
public import P.Consequences.F.FibonacciRadicalLowerBound
public import P.Consequences.P.PowerfulFibonacciFiniteness
public import P.Consequences.S.SimplePrimesFromRadicalLowerBound
public import P.Consequences.G.GeometricPowerSumFiniteness
public import P.Consequences.T.ThreeHalvesPowerIntegerGap
public import P.Consequences.E.EventualPowerRemainderEstimate
public import P.Consequences.R.RescaledEpsilonBoundTransfer
public import P.Consequences.L.LogarithmicBoundFromPowerEstimate
public import P.Consequences.L.LargePrimeFactorsOfShiftedPowers
public import P.Consequences.A.AbcConjectureConsequencesCatalogue

@[expose] public section

namespace ArithmeticResults

theorem abc_implies_cube_square_gap : AbcImpliesCubeSquareGap :=
  abc_implies_cube_square_gap2 naturalRadical_properties integer_abc_of_natural_abc weighted_power_gap_of_integer_abc
      cube_square_gap_of_weighted_power_gap

theorem abc_implies_finite_power_differences : AbcImpliesFinitePowerDifferences :=
  abc_implies_finite_power_differences2 naturalRadical_properties integer_abc_of_natural_abc
      weighted_power_gap_of_integer_abc power_difference_finite_of_weighted_gap

theorem abc_implies_perfect_power_gap : AbcImpliesPerfectPowerGap :=
  abc_implies_perfect_power_gap2 naturalRadical_properties integer_abc_of_natural_abc weighted_power_gap_of_integer_abc
    perfect_power_gap_of_weighted_power_gap

theorem abc_implies_weighted_fermat_catalan : AbcImpliesWeightedFermatCatalan :=
  abc_implies_weighted_fermat_catalan2 naturalRadical_properties radical_pow_le_of_multiplicity reciprocal_triple_gap
      integer_abc_of_natural_abc
    weighted_full_triple_of_integer_abc fermat_catalan_of_full_triple_bound

theorem abc_implies_finite_high_power_sums : AbcImpliesFiniteHighPowerSums :=
  abc_implies_finite_high_power_sums2 naturalRadical_properties radical_pow_le_of_multiplicity reciprocal_triple_gap
      integer_abc_of_natural_abc
    weighted_full_triple_of_integer_abc fermat_catalan_of_full_triple_bound finite_triples_of_unit_coefficients

theorem abc_implies_asymptotic_wt_fermat : AbcImpliesAsymptoticWeightedFermat :=
  abc_implies_asymptotic_weighted_fermat naturalRadical_properties radical_pow_le_of_multiplicity integer_abc_of_natural_abc
    weighted_full_triple_of_integer_abc asymptotic_fermat_of_full_triple_bound

theorem abc_implies_radical_block_uniqueness : AbcImpliesRadicalBlockUniqueness :=
  abc_implies_radical_block_uniqueness2 naturalRadical_properties radical_agreement_bound radical_agreement_run_bounded

theorem abc_implies_finite_poly_factorials : AbcImpliesFinitePolynomialFactorials :=
  abc_implies_finite_poly_factorials2 naturalRadical_properties natural_radical_le_four_pow_of_smooth
      polynomial_depression_identity factorial_power_lt_twice_nat_abs
    integer_abc_of_natural_abc factorial_bound_of_triple_bound polynomial_factorial_finite_of_bounds

theorem abc_implies_finite_fact_plus_one_sq : AbcImpliesFiniteFactorialPlusOneSq :=
  abc_implies_finite_factorial_plus_one_sq naturalRadical_properties natural_radical_le_four_pow_of_smooth
      factorial_succ_square_consequence
    factorial_square_finite_of_bound

theorem abc_implies_non_wieferich_count_bound : AbcImpliesNonWieferichCountBound :=
  abc_implies_non_wieferich_count_bound2 naturalRadical_properties radical_pow_le_of_multiplicity
      triple_bound_mono_const exact_prime_dvd_pow_sub_one
    powerful_part_bound_of_natural_abc primitive_density_of_powerful_bound non_wieferich_count_of_primitive_density

theorem abc_implies_finite_powerful_triples : AbcImpliesFinitePowerfulTriples :=
  abc_implies_finite_powerful_triples2 naturalRadical_properties radical_pow_le_of_multiplicity powerful_triple_consequence
    powerful_triple_finite_of_bound

theorem abc_implies_shifted_pow_radical_bound : AbcImpliesShiftedPowerRadicalBound :=
  abc_implies_shifted_power_radical_bound naturalRadical_properties integer_abc_of_natural_abc shifted_power_bound_of_integer_abc
    shifted_power_radical_lower_of_inequality

theorem abc_implies_finite_powerful_shifts : AbcImpliesFinitePowerfulShifts :=
  abc_implies_finite_powerful_shifts2 naturalRadical_properties radical_pow_le_of_multiplicity integer_abc_of_natural_abc
    shifted_power_bound_of_integer_abc shifted_power_radical_lower_of_inequality powerful_power_finite_of_radical_lower

theorem abc_implies_finite_pwr_fact_shifts : AbcImpliesFinitePowerfulFactShifts :=
  abc_implies_finite_powerful_fact_shifts naturalRadical_properties radical_pow_le_of_multiplicity natural_radical_le_four_pow_of_smooth
    integer_abc_of_natural_abc factorial_shift_radical_consequence powerful_factorial_finite_of_bound

theorem abc_implies_fibonacci_radical_bound : AbcImpliesFibonacciRadicalBound :=
  abc_implies_fibonacci_radical_bound2 naturalRadical_properties fibonacci_lucas_square_identity integer_abc_of_natural_abc
    fibonacci_bound_of_integer_abc fibonacci_radical_lower_of_inequality

theorem abc_implies_finite_powerful_fibonacci : AbcImpliesFinitePowerfulFibonacci :=
  abc_implies_finite_powerful_fibonacci2 naturalRadical_properties radical_pow_le_of_multiplicity fibonacci_lucas_square_identity
    integer_abc_of_natural_abc fibonacci_bound_of_integer_abc fibonacci_radical_lower_of_inequality
    powerful_fib_finite_of_radical_lower

theorem abc_implies_inf_simple_fib_primes : AbcImpliesInfiniteSimpleFibPrimes :=
  abc_implies_infinite_simple_fib_primes naturalRadical_properties radical_pow_le_of_multiplicity fibonacci_lucas_square_identity
    integer_abc_of_natural_abc fibonacci_bound_of_integer_abc fibonacci_radical_lower_of_inequality
    simple_primes_of_radical_lower

theorem abc_implies_finite_geom_sum_powers : AbcImpliesFiniteGeometricSumPowers :=
  abc_implies_finite_geometric_sum_powers naturalRadical_properties geometric_sum_bound_of_natural_abc finite_geometric_power_solutions

theorem abc_implies_three_halves_power_gap : AbcImpliesThreeHalvesPowerGap :=
  abc_implies_three_halves_power_gap2 naturalRadical_properties triple_bound_mono_const integer_abc_of_natural_abc
    rational_power_gap_of_integer_abc three_halves_gap_of_rational_power_gap

theorem abc_implies_quotient_remainder_bound : AbcImpliesQuotientRemainderBound :=
  abc_implies_quotient_remainder_bound2 naturalRadical_properties triple_bound_mono_const integer_abc_of_natural_abc
    rational_power_gap_of_integer_abc three_halves_gap_of_rational_power_gap eventual_bound_of_power_div_mod

theorem abc_implies_equal_radical_gap : AbcImpliesEqualRadicalGap :=
  abc_implies_equal_radical_gap2 naturalRadical_properties equal_radical_bound_of_natural_abc bound_of_four_delta_estimate

theorem abc_implies_smooth_coprime_sum_bound : AbcImpliesSmoothCoprimeSumBound :=
  abc_implies_smooth_coprime_sum_bound2 natural_radical_le_four_pow_of_smooth smooth_sum_bound_of_natural_abc log_bound_of_power_estimate

theorem abc_implies_large_pow_minus_one_fac : AbcImpliesLargePowerMinusOneFactor :=
  abc_implies_large_power_minus_one_factor naturalRadical_properties divisor_count_le_rpow2 integer_abc_of_natural_abc
    shifted_power_bound_of_integer_abc shifted_power_radical_lower_of_inequality large_prime_factor_of_radical_and_divisors

theorem abc_formulation_equivalence : AbcFormulationEquivalence :=
  abc_formulation_equivalence2 natural_radical_eq_radical uniform_bounds_equiv_of_radical

open StatementData

variable {ε K : ℝ}

theorem effective_abc_inequality_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : IntegerAbcInequalityAt ε K :=
  integer_abc_of_natural_abc naturalRadical_properties ε K hε h

theorem effective_perfect_power_gap_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : WeightedPowerGapInequalityAt ε K :=
  weighted_power_gap_of_integer_abc naturalRadical_properties ε K hε (effective_abc_inequality_at hε h)

theorem effective_weighted_fermat_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : WeightedFullTripleInequalityAt ε K :=
  weighted_full_triple_of_integer_abc naturalRadical_properties radical_pow_le_of_multiplicity ε K hε (effective_abc_inequality_at hε h)

theorem effective_radical_block_uniqueness (h : AbcInequalityAt (1 / 2) K) : MatchingRadicalTripleBoundAt K :=
  radical_agreement_bound naturalRadical_properties K h

theorem effective_factorial_plus_one_sq_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : FactorialPlusOneSquareBoundAt ε K :=
  factorial_succ_square_consequence naturalRadical_properties natural_radical_le_four_pow_of_smooth ε K hε h

theorem effective_poly_factorial_bound_at (hε : 0 < ε) (h : AbcInequalityAt ε K) :
    ShiftedPowerFactorialBoundAt ε K :=
  factorial_bound_of_triple_bound naturalRadical_properties natural_radical_le_four_pow_of_smooth ε K hε
    (effective_abc_inequality_at hε h)

theorem effective_non_wieferich_bound_at (hε : 0 < ε) (hK : 1 ≤ K) (h : AbcInequalityAt ε K) :
    PowerMinusOnePowerfulPartBoundAt ε K :=
  powerful_part_bound_of_natural_abc naturalRadical_properties radical_pow_le_of_multiplicity ε K hε hK h

theorem effective_powerful_triples_bound (h : AbcInequalityAt (1 / 6) K) : ConsecutivePowerfulTripleBoundAt K :=
  powerful_triple_consequence naturalRadical_properties radical_pow_le_of_multiplicity K h

theorem effective_shifted_pow_radical_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : ShiftedPowerRadicalInequalityAt ε K :=
  shifted_power_bound_of_integer_abc naturalRadical_properties ε K hε (effective_abc_inequality_at hε h)

theorem effective_powerful_fact_shifts_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : ShiftedFactorialRadicalInequalityAt ε K :=
  factorial_shift_radical_consequence naturalRadical_properties natural_radical_le_four_pow_of_smooth ε K hε
      (effective_abc_inequality_at hε h)

theorem effective_fibonacci_radical_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : FibonacciRadicalInequalityAt ε K :=
  fibonacci_bound_of_integer_abc naturalRadical_properties fibonacci_lucas_square_identity ε K hε (effective_abc_inequality_at hε h)

theorem effective_geom_sum_powers_bound (h : AbcInequalityAt (1 / 17) K) : GeometricSumPowerBoundAt K :=
  geometric_sum_bound_of_natural_abc naturalRadical_properties K h

theorem effective_three_halves_power_gap_at (hε : 0 < ε) (hK : 1 ≤ K) (h : AbcInequalityAt ε K) : RationalPowerIntegerGapAt ε K :=
  rational_power_gap_of_integer_abc naturalRadical_properties ε K hε hK (effective_abc_inequality_at hε h)

theorem effective_equal_radical_gap_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : EqualRadicalInequalityAt ε K :=
  equal_radical_bound_of_natural_abc naturalRadical_properties ε K hε h

theorem effective_smooth_coprime_sum_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : AbcSmoothBound ε K :=
  smooth_sum_bound_of_natural_abc natural_radical_le_four_pow_of_smooth ε K hε h

theorem effective_natural_abc_corollary_at (hε : 0 < ε) (h : AbcInequalityAt ε K) : PrimePowerDivisorSumBoundAt ε K :=
  prime_power_sum_bound_of_natural_abc naturalRadical_properties ε K hε h

theorem three_halves_pow_dist_int_gt (hK : 1 ≤ K) (h : AbcInequalityAt (1 / 4) K) {k : ℕ}
    (hkBound2 : K ^ 4 * 12 ^ 5 < (1024 / 729) ^ k) (q : ℤ) :
    ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q| := by
  refine three_halves_gap_of_exp_bound (by linarith)
    (effective_three_halves_power_gap_at (by norm_num) hK h) (Nat.one_le_iff_ne_zero.2 ?_) hkBound2 q
  rintro rfl
  linarith [one_le_pow₀ (n := 4) hK, (pow_zero ((1024 : ℝ) / 729)) ▸ hkBound2]

end ArithmeticResults
