/- Reading edition
Combines the abc conjecture with assumed radical properties and reduction lemmas to derive
many consequences, including perfect power gaps, powerful number finiteness, Fibonacci
radical bounds, and Fermat–Catalan statements.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem abc_exists_natural_const_ge_one (hMono : NaturalInequalityMonotone) (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ AbcInequalityAt ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right K 1, hMono ε K (max K 1) (le_max_left K 1) hK⟩

theorem abc_exists_refined_const (hSplitData : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, IntegerAbcInequalityAt ε K :=
  (habc ε hε).imp fun K hK => hRadicalAux hSplitData ε K hε hK

theorem abc_exists_twice_refined_const (hSplitData : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (habc : ExplicitEstimateStatements) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, WeightedPowerGapInequalityAt ε K :=
  (abc_exists_refined_const hSplitData hRadicalAux habc ε hε).imp fun K hK => hPowerGapBound hSplitData ε K hε hK

theorem abc_exists_powerful_refined_const (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hBCEqA : WeightedFullTripleOfIntegerAbc) (habc : ExplicitEstimateStatements) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, WeightedFullTripleInequalityAt ε K :=
  (abc_exists_refined_const hSplitData hRadicalAux habc ε hε).imp fun K hK => hBCEqA hSplitData hFullOfEq ε K hε hK

theorem abc_implies_cube_square_gap2 (hSplitData : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (hBound10 : CubeSquareGapOfWeightedPowerGap) : AbcImpliesCubeSquareGap := fun habc =>
  hBound10 (abc_exists_twice_refined_const hSplitData hRadicalAux hPowerGapBound habc)

theorem abc_implies_finite_power_differences2 (hSplitData : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hPowerGapBound : WeightedPowerGapOfIntegerAbc) (hFiniteDifferences : PowerDifferenceFiniteOfWeightedGap) : AbcImpliesFinitePowerDifferences := fun habc =>
  hFiniteDifferences (abc_exists_twice_refined_const hSplitData hRadicalAux hPowerGapBound habc (1 / 11) (by norm_num))

theorem abc_implies_perfect_power_gap2 (hSplitData : NaturalRadicalProperties)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hPowerGapBound : WeightedPowerGapOfIntegerAbc)
    (hPerfectPowerGap : PerfectPowerGapOfWeightedPowerGap) : AbcImpliesPerfectPowerGap := fun habc =>
  hPerfectPowerGap (abc_exists_twice_refined_const hSplitData hRadicalAux hPowerGapBound habc)

theorem abc_implies_weighted_fermat_catalan2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hLAux3 : ReciprocalTripleGap) (hRadicalAux : IntegerAbcOfNaturalAbc) (hBCEqA : WeightedFullTripleOfIntegerAbc)
    (hWeightedFermatCatalan : FermatCatalanOfFullTripleBound) : AbcImpliesWeightedFermatCatalan := fun habc =>
  hWeightedFermatCatalan hLAux3
    (abc_exists_powerful_refined_const hSplitData hFullOfEq hRadicalAux hBCEqA habc (1 / 83) (by norm_num))

theorem abc_implies_finite_high_power_sums2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hLAux3 : ReciprocalTripleGap) (hRadicalAux : IntegerAbcOfNaturalAbc) (hBCEqA : WeightedFullTripleOfIntegerAbc)
    (hWeightedFermatCatalan : FermatCatalanOfFullTripleBound) (hWeightedTransfer : HighPowerSumFiniteOfFermatCatalan) :
    AbcImpliesFiniteHighPowerSums := fun habc =>
  hWeightedTransfer (abc_implies_weighted_fermat_catalan2 hSplitData hFullOfEq hLAux3 hRadicalAux hBCEqA hWeightedFermatCatalan habc)

theorem abc_implies_asymptotic_weighted_fermat (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hBCEqA : WeightedFullTripleOfIntegerAbc)
    (hAsymptoticWeightedFermat : AsymptoticFermatOfFullTripleBound) : AbcImpliesAsymptoticWeightedFermat := fun habc =>
  hAsymptoticWeightedFermat (abc_exists_powerful_refined_const hSplitData hFullOfEq hRadicalAux hBCEqA habc (1 / 6) (by norm_num))

theorem abc_implies_radical_block_uniqueness2 (hSplitData : NaturalRadicalProperties) (hModular : RadicalTripleBoundOfNaturalAbc)
    (hRadicalBlockUniqueness : RadicalBlockUniquenessOfTripleBound) : AbcImpliesRadicalBlockUniqueness := fun habc =>
  hRadicalBlockUniqueness ((habc (1 / 2) (by norm_num)).imp fun K hK => hModular hSplitData K hK)

theorem abc_implies_finite_poly_factorials2 (hSplitData : NaturalRadicalProperties) (hCoprimeAux : SmoothRadicalBound)
    (hPolynomialAux3 : PolynomialDepressionIdentity) (hFactorialAux3 : FactorialPowerIndexBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : PowerFactorialBoundOfIntegerAbc)
    (hFinitePolynomialFactorials : PolynomialFactorialFiniteOfBounds) : AbcImpliesFinitePolynomialFactorials := fun habc =>
  hFinitePolynomialFactorials hPolynomialAux3 hFactorialAux3 fun ε hε =>
    (abc_exists_refined_const hSplitData hRadicalAux habc ε hε).imp fun K hK =>
      hModular hSplitData hCoprimeAux ε K hε hK

theorem abc_implies_finite_factorial_plus_one_sq (hSplitData : NaturalRadicalProperties) (hCoprimeAux : SmoothRadicalBound)
    (hModular : FactorialSquareBoundOfNaturalAbc) (hFixedExponentTransfer : FactorialSquareFiniteOfBound) : AbcImpliesFiniteFactorialPlusOneSq :=
  fun habc => hFixedExponentTransfer ⟨1, (habc 1 one_pos).imp fun K hK => hModular hSplitData hCoprimeAux 1 K one_pos hK⟩

theorem abc_implies_non_wieferich_count_bound2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hMono : NaturalInequalityMonotone) (hExistence6 : SimpleDivisorNonWieferich) (hModular : PowerfulPartBoundOfNaturalAbc)
    (hCount4 : PrimitiveDensityOfPowerfulPartBound) (hCountTransfer : NonWieferichCountOfPrimitiveDensity) : AbcImpliesNonWieferichCountBound :=
  fun habc => hCountTransfer hExistence6 <| hCount4 fun ε hε =>
    (abc_exists_natural_const_ge_one hMono habc ε hε).imp fun K hK => hModular hSplitData hFullOfEq ε K hε hK.1 hK.2

theorem abc_implies_finite_powerful_triples2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hModular : PowerfulTripleBoundOfNaturalAbc) (hSixthTransfer : PowerfulTripleFiniteOfBound) : AbcImpliesFinitePowerfulTriples :=
  fun habc => hSixthTransfer ((habc (1 / 6) (by norm_num)).imp fun K hK => hModular hSplitData hFullOfEq K hK)

theorem abc_implies_shifted_power_radical_bound (hSplitData : NaturalRadicalProperties) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hModular : ShiftedPowerBoundOfIntegerAbc) (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) : AbcImpliesShiftedPowerRadicalBound :=
  fun habc => hPowerMinusOneAux fun ε hε =>
    (abc_exists_refined_const hSplitData hRadicalAux habc ε hε).imp fun K hK => hModular hSplitData ε K hε hK

theorem abc_implies_finite_powerful_shifts2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : ShiftedPowerBoundOfIntegerAbc)
    (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) (hSixthTransfer : PowerfulPowerFiniteOfRadicalLower) :
    AbcImpliesFinitePowerfulShifts := fun habc =>
  hSixthTransfer hFullOfEq (abc_implies_shifted_power_radical_bound hSplitData hRadicalAux hModular hPowerMinusOneAux habc)

theorem abc_implies_finite_powerful_fact_shifts (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hCoprimeAux : SmoothRadicalBound) (hRadicalAux : IntegerAbcOfNaturalAbc)
    (hModular : ShiftedFactorialBoundOfIntegerAbc) (hSixthTransfer : PowerfulFactorialFiniteOfBound) :
    AbcImpliesFinitePowerfulFactShifts := fun habc =>
  hSixthTransfer hFullOfEq <| (abc_exists_refined_const hSplitData hRadicalAux habc (1 / 4) (by norm_num)).imp
    fun K hK => hModular hSplitData hCoprimeAux (1 / 4) K (by norm_num) hK

theorem abc_implies_fibonacci_radical_bound2 (hSplitData : NaturalRadicalProperties) (hSplitAux5 : FibonacciLucasSquareIdentity)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) : AbcImpliesFibonacciRadicalBound := fun habc =>
  hFibonacciRadicalBound fun ε hε =>
    (abc_exists_refined_const hSplitData hRadicalAux habc ε hε).imp fun K hK => hModular hSplitData hSplitAux5 ε K hε hK

theorem abc_implies_finite_powerful_fibonacci2 (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hSplitAux5 : FibonacciLucasSquareIdentity) (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) (hSixthTransfer : PowerfulFibFiniteOfRadicalLower) :
    AbcImpliesFinitePowerfulFibonacci := fun habc =>
  hSixthTransfer hFullOfEq (abc_implies_fibonacci_radical_bound2 hSplitData hSplitAux5 hRadicalAux hModular hFibonacciRadicalBound habc)

theorem abc_implies_infinite_simple_fib_primes (hSplitData : NaturalRadicalProperties) (hFullOfEq : KFullRadicalPowerBound)
    (hSplitAux5 : FibonacciLucasSquareIdentity) (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : FibonacciBoundOfIntegerAbc)
    (hFibonacciRadicalBound : FibonacciRadicalLowerOfInequality) (hExistence6 : SimpleFibPrimesOfRadicalLower) :
    AbcImpliesInfiniteSimpleFibPrimes := fun habc =>
  hExistence6 hFullOfEq (abc_implies_fibonacci_radical_bound2 hSplitData hSplitAux5 hRadicalAux hModular hFibonacciRadicalBound habc)

theorem abc_implies_finite_geometric_sum_powers (hSplitData : NaturalRadicalProperties) (hModular : GeometricSumBoundOfNaturalAbc)
    (hFiniteGeometricSumPowers : GeometricSumPowerFiniteOfBound) : AbcImpliesFiniteGeometricSumPowers := fun habc =>
  hFiniteGeometricSumPowers ((habc (1 / 17) (by norm_num)).imp fun K hK => hModular hSplitData K hK)

theorem abc_implies_three_halves_power_gap2 (hSplitData : NaturalRadicalProperties) (hMono : NaturalInequalityMonotone)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : RationalPowerGapOfIntegerAbc)
    (hThreeHalvesPowerGap : ThreeHalvesGapOfRationalPowerGap) : AbcImpliesThreeHalvesPowerGap := fun habc => by
  obtain ⟨K, hK1, hK⟩ := abc_exists_natural_const_ge_one hMono habc (1 / 4) (by norm_num)
  exact hThreeHalvesPowerGap ⟨K, by linarith,
    hModular hSplitData (1 / 4) K (by norm_num) hK1 (hRadicalAux hSplitData (1 / 4) K (by norm_num) hK)⟩

theorem abc_implies_quotient_remainder_bound2 (hSplitData : NaturalRadicalProperties) (hMono : NaturalInequalityMonotone)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : RationalPowerGapOfIntegerAbc)
    (hThreeHalvesPowerGap : ThreeHalvesGapOfRationalPowerGap) (hGapTransfer : ThreePowerRemainderOfThreeHalvesGap) :
    AbcImpliesQuotientRemainderBound := fun habc =>
  hGapTransfer (abc_implies_three_halves_power_gap2 hSplitData hMono hRadicalAux hModular hThreeHalvesPowerGap habc)

theorem abc_implies_equal_radical_gap2 (hSplitData : NaturalRadicalProperties) (hModular : EqualRadicalBoundOfNaturalAbc)
    (hEqualRadicalGap : EqualRadicalGapOfInequality) : AbcImpliesEqualRadicalGap := fun habc =>
  hEqualRadicalGap fun ε hε => (habc ε hε).imp fun K hK => hModular hSplitData ε K hε hK

theorem abc_implies_smooth_coprime_sum_bound2 (hCoprimeAux : SmoothRadicalBound)
    (hModular : SmoothSumBoundOfNaturalAbc) (hHomogeneousAux : SmoothCoprimeSumOfInequality) : AbcImpliesSmoothCoprimeSumBound :=
  fun habc => hHomogeneousAux <| (habc 1 one_pos).elim fun K hK =>
    ⟨1, K, one_pos, hModular hCoprimeAux 1 K one_pos hK⟩

theorem abc_implies_large_power_minus_one_factor (hSplitData : NaturalRadicalProperties) (hArithmeticAux4 : DivisorCountSubpowerBound2)
    (hRadicalAux : IntegerAbcOfNaturalAbc) (hModular : ShiftedPowerBoundOfIntegerAbc)
    (hPowerMinusOneAux : ShiftedPowerRadicalLowerOfInequality) (hLargeFactor : LargePrimeFactorOfRadicalAndDivisors) : AbcImpliesLargePowerMinusOneFactor :=
  fun habc =>
    hLargeFactor hArithmeticAux4 (abc_implies_shifted_power_radical_bound hSplitData hRadicalAux hModular hPowerMinusOneAux habc)

theorem abc_formulation_equivalence2 (hIndexAux4 : NaturalRadicalCompatibility) (hIndexBounds : AbcEquivalenceOfRadicalCompatibility) :
    AbcFormulationEquivalence :=
  hIndexBounds hIndexAux4

end ArithmeticResults
