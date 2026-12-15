/- Reading edition
Defines arithmetic predicates and proposed consequences of the abc conjecture involving
perfect powers, factorials, Fibonacci numbers, prime divisors and radical bounds.
-/

module
public import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants

@[expose] public section

namespace ArithmeticResults

open StatementData

def integerRadical (n : ℤ) : ℕ := abcRadical n.natAbs

def IsPowerful2 (n : ℕ) : Prop := 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n

def IsKFull (k n : ℕ) : Prop := 0 < n ∧ ∀ l : ℕ, l.Prime → l ∣ n → l ^ k ∣ n

def IsPerfectPower (n : ℕ) : Prop := ∃ x m : ℕ, 2 ≤ m ∧ n = x ^ m

def AbcFormulationEquivalence : Prop := ExplicitEstimateStatements ↔ AuxiliaryTheory.AbcWithArbitraryConstant

def CubeSquareGapBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ x y : ℤ, x ^ 3 ≠ y ^ 2 →
    c * |(x : ℝ)| ^ ((1 : ℝ) / 2 - δ) ≤ |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|

def WeightedPowerDifferenceFiniteness : Prop :=
  ∀ A B k : ℤ, A ≠ 0 → B ≠ 0 → k ≠ 0 →
    {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 2 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
      (s.2.2.1, s.2.2.2) ≠ (2, 2) ∧ A * (s.1 : ℤ) ^ s.2.2.1 - B * (s.2.1 : ℤ) ^ s.2.2.2 = k}.Finite

def PerfectPowerGapBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ u v : ℕ, 0 < u → u < v → IsPerfectPower u → IsPerfectPower v →
    c * (v : ℝ) ^ ((1 : ℝ) / 6 - δ) ≤ (v : ℝ) - u

def WeightedFermatCatalanFiniteness : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 →
    {t : ℤ × ℤ × ℤ | ∃ (x y z : ℤ) (p q r : ℕ), 0 < p ∧ 0 < q ∧ 0 < r ∧
      (1 : ℚ) / p + 1 / q + 1 / r < 1 ∧ x * y * z ≠ 0 ∧ Int.gcd (Int.gcd x y) z = 1 ∧
      A * x ^ p + B * y ^ q = C * z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def PrimitiveHighPowerSumFiniteness : Prop :=
  {t : ℕ × ℕ × ℕ | ∃ x y z p q r : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 3 ≤ p ∧ 3 ≤ q ∧ 3 ≤ r ∧
    Nat.gcd (Nat.gcd x y) z = 1 ∧ x ^ p + y ^ q = z ^ r ∧ t = (x ^ p, y ^ q, z ^ r)}.Finite

def AsymptoticWeightedFermat : Prop :=
  ∀ A B C : ℤ, A ≠ 0 → B ≠ 0 → C ≠ 0 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x y z : ℤ,
    x * y * z ≠ 0 → Int.gcd (Int.gcd x y) z = 1 → A * x ^ n + B * y ^ n = C * z ^ n →
      |x * y * z| = 1

def RadicalBlockUniqueness : Prop :=
  ∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, abcRadical (x + i) = abcRadical (y + i)) → x = y

def PolynomialFactorialFiniteness : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree →
    {s : ℤ × ℕ | P.eval s.1 = (Nat.factorial s.2 : ℤ)}.Finite

def FactorialPlusOneSquareFiniteness : Prop := {s : ℕ × ℕ | Nat.factorial s.1 + 1 = s.2 ^ 2}.Finite

def NonWieferichPrimeCountLowerBound : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * Real.log X ≤ (((Finset.range (X + 1)).filter
      (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card : ℝ)

def ConsecutivePowerfulTripleFiniteness : Prop := {n : ℕ | IsPowerful2 n ∧ IsPowerful2 (n + 1) ∧ IsPowerful2 (n + 2)}.Finite

def ShiftedPowerRadicalLowerBound : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (a : ℤ) ^ n + b ≠ 0 → c * (a : ℝ) ^ ((n : ℝ) * (1 - δ)) ≤ integerRadical ((a : ℤ) ^ n + b)

def PowerfulShiftedPowerFiniteness : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ b : ℤ, b ≠ 0 → {n : ℕ | IsPowerful2 ((a : ℤ) ^ n + b).natAbs}.Finite

def PowerfulShiftedFactorialFiniteness : Prop :=
  ∀ b : ℤ, b ≠ 0 → {n : ℕ | IsPowerful2 ((Nat.factorial n : ℤ) + b).natAbs}.Finite

def FibonacciRadicalLowerBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ abcRadical (Nat.fib n)

def PowerfulFibonacciFiniteness : Prop := {n : ℕ | IsPowerful2 (Nat.fib n)}.Finite

def InfiniteSimpleFibonacciPrimeDivisors : Prop :=
  {p : ℕ | p.Prime ∧ ∃ n : ℕ, p ∣ Nat.fib n ∧ ¬ p ^ 2 ∣ Nat.fib n}.Infinite

def GeometricSumPowerFiniteness : Prop :=
  {s : ℕ × ℕ × ℕ × ℕ | 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ 3 ≤ s.2.2.1 ∧ 2 ≤ s.2.2.2 ∧
    ∑ i ∈ Finset.range s.2.2.1, s.1 ^ i = s.2.1 ^ s.2.2.2}.Finite

def ThreeHalvesPowerIntegerGap : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ q : ℤ, ((3 : ℝ) / 4) ^ k < |((3 : ℝ) / 2) ^ k - q|

def ThreePowerQuotientRemainderBound : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 3 ^ k % 2 ^ k + 3 ^ k / 2 ^ k < 2 ^ k

def EqualRadicalGapBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ a b : ℕ, 0 < a → 0 < b → abcRadical a = abcRadical (a + b) →
    κ * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ) ≤ b

def SmoothCoprimeSumBound : Prop :=
  ∃ C : ℝ, ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b →
    (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) → ((a + b : ℕ) : ℝ) ≤ Real.exp (C * y)

def PowerMinusOneLargePrimeFactor : Prop :=
  ∀ a : ℕ, 2 ≤ a → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p

def AbcImpliesCubeSquareGap : Prop := ExplicitEstimateStatements → CubeSquareGapBound

def AbcImpliesFinitePowerDifferences : Prop := ExplicitEstimateStatements → WeightedPowerDifferenceFiniteness

def AbcImpliesPerfectPowerGap : Prop := ExplicitEstimateStatements → PerfectPowerGapBound

def AbcImpliesWeightedFermatCatalan : Prop := ExplicitEstimateStatements → WeightedFermatCatalanFiniteness

def AbcImpliesFiniteHighPowerSums : Prop := ExplicitEstimateStatements → PrimitiveHighPowerSumFiniteness

def AbcImpliesAsymptoticWeightedFermat : Prop := ExplicitEstimateStatements → AsymptoticWeightedFermat

def AbcImpliesRadicalBlockUniqueness : Prop := ExplicitEstimateStatements → RadicalBlockUniqueness

def AbcImpliesFinitePolynomialFactorials : Prop := ExplicitEstimateStatements → PolynomialFactorialFiniteness

def AbcImpliesFiniteFactorialPlusOneSq : Prop := ExplicitEstimateStatements → FactorialPlusOneSquareFiniteness

def AbcImpliesNonWieferichCountBound : Prop := ExplicitEstimateStatements → NonWieferichPrimeCountLowerBound

def AbcImpliesFinitePowerfulTriples : Prop := ExplicitEstimateStatements → ConsecutivePowerfulTripleFiniteness

def AbcImpliesShiftedPowerRadicalBound : Prop := ExplicitEstimateStatements → ShiftedPowerRadicalLowerBound

def AbcImpliesFinitePowerfulShifts : Prop := ExplicitEstimateStatements → PowerfulShiftedPowerFiniteness

def AbcImpliesFinitePowerfulFactShifts : Prop := ExplicitEstimateStatements → PowerfulShiftedFactorialFiniteness

def AbcImpliesFibonacciRadicalBound : Prop := ExplicitEstimateStatements → FibonacciRadicalLowerBound

def AbcImpliesFinitePowerfulFibonacci : Prop := ExplicitEstimateStatements → PowerfulFibonacciFiniteness

def AbcImpliesInfiniteSimpleFibPrimes : Prop := ExplicitEstimateStatements → InfiniteSimpleFibonacciPrimeDivisors

def AbcImpliesFiniteGeometricSumPowers : Prop := ExplicitEstimateStatements → GeometricSumPowerFiniteness

def AbcImpliesThreeHalvesPowerGap : Prop := ExplicitEstimateStatements → ThreeHalvesPowerIntegerGap

def AbcImpliesQuotientRemainderBound : Prop := ExplicitEstimateStatements → ThreePowerQuotientRemainderBound

def AbcImpliesEqualRadicalGap : Prop := ExplicitEstimateStatements → EqualRadicalGapBound

def AbcImpliesSmoothCoprimeSumBound : Prop := ExplicitEstimateStatements → SmoothCoprimeSumBound

def AbcImpliesLargePowerMinusOneFactor : Prop := ExplicitEstimateStatements → PowerMinusOneLargePrimeFactor

end ArithmeticResults
