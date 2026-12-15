/- Reading edition
Defines radical estimates, quantitative consequences of the abc inequality, and
implications connecting these bounds to finiteness, prime divisor, and integer
approximation statements.
-/

module
public import P.Consequences.A.AbcConjectureArithmeticConsequences

@[expose] public section

namespace ArithmeticResults

open StatementData

def NaturalRadicalCompatibility : Prop := ∀ m : ℕ, abcRadical m = UniqueFactorizationMonoid.radical m

def NaturalRadicalProperties : Prop :=
  (∀ m n : ℕ, abcRadical (m * n) ≤ abcRadical m * abcRadical n) ∧ (∀ m k : ℕ, 0 < k → abcRadical (m ^ k) = abcRadical m) ∧
    (∀ m : ℕ, 0 < m → abcRadical m ≤ m) ∧ (∀ m n : ℕ, m ∣ n → n ≠ 0 → abcRadical m ≤ abcRadical n)

def KFullRadicalPowerBound : Prop := ∀ k n : ℕ, IsKFull k n → abcRadical n ^ k ≤ n

def SmoothRadicalBound : Prop :=
  ∀ m y : ℕ, m ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ y) → abcRadical m ≤ 4 ^ y

def NaturalInequalityMonotone : Prop := ∀ ε K K' : ℝ, K ≤ K' → AbcInequalityAt ε K → AbcInequalityAt ε K'

def ReciprocalTripleGap : Prop :=
  ∀ p q r : ℕ, 0 < p → 0 < q → 0 < r → (1 : ℚ) / p + 1 / q + 1 / r < 1 →
    (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42

def PolynomialDepressionIdentity : Prop :=
  ∀ P : Polynomial ℤ, 2 ≤ P.natDegree → ∃ R : Polynomial ℤ, R.natDegree ≤ P.natDegree - 2 ∧
    ∀ x : ℤ, (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1) * P.eval x =
      (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1)) ^ P.natDegree +
        R.eval (P.natDegree * P.leadingCoeff * x + P.coeff (P.natDegree - 1))

def FactorialPowerIndexBound : Prop :=
  ∀ (c z : ℤ) (d n : ℕ), 2 ≤ d → c ≠ 0 → c * (Nat.factorial n : ℤ) = z ^ d → n < 2 * c.natAbs

def FibonacciLucasSquareIdentity : Prop :=
  ∀ n : ℕ, (2 * (Nat.fib (n + 1) : ℤ) - Nat.fib n) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n

def SimpleDivisorNonWieferich : Prop :=
  ∀ a n p : ℕ, 2 ≤ a → p.Prime → p ∣ a ^ n - 1 → ¬ p ^ 2 ∣ a ^ n - 1 →
    ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1

def DivisorCountSubpowerBound2 : Prop :=
  ∀ h : ℝ, 0 < h → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ h

def simplePrimePart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

def IntegerAbcInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℤ, a + b + c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (Int.gcd a b : ℝ) *
      (integerRadical (a / (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) * (c / (Int.gcd a b : ℤ))) : ℝ) ^
        (1 + ε)

def WeightedPowerGapInequalityAt (ε K : ℝ) : Prop :=
  ∀ (A B x y : ℤ) (m n : ℕ), A ≠ 0 → B ≠ 0 → x ≠ 0 → y ≠ 0 → 1 ≤ m → 1 ≤ n →
    A * x ^ m - B * y ^ n ≠ 0 →
    (max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|) ^ (1 - (1 + ε) * ((1 : ℝ) / m + 1 / n)) ≤
      K * ((integerRadical (A * B) : ℝ) * |((A * x ^ m - B * y ^ n : ℤ) : ℝ)|) ^ (1 + ε)

def WeightedFullTripleInequalityAt (ε K : ℝ) : Prop :=
  ∀ (A B C u v w : ℤ) (p q r : ℕ), 1 ≤ p → 1 ≤ q → 1 ≤ r → A * B * C * u * v * w ≠ 0 →
    Int.gcd (Int.gcd u v) w = 1 → IsKFull p u.natAbs → IsKFull q v.natAbs → IsKFull r w.natAbs →
    A * u + B * v = C * w →
    (max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|)) ^
        (1 - (1 + ε) * ((1 : ℝ) / p + 1 / q + 1 / r)) ≤ K * |(A : ℝ) * B * C| ^ (2 + ε)

def MatchingRadicalTripleBoundAt (K : ℝ) : Prop :=
  ∀ x y : ℕ, 0 < x → x < y → (∀ i ≤ 2, abcRadical (x + i) = abcRadical (y + i)) → (y : ℝ) ≤ K ^ 2

def FactorialPlusOneSquareBoundAt (ε K : ℝ) : Prop :=
  ∀ n m : ℕ, Nat.factorial n + 1 = m ^ 2 → (m : ℝ) ≤ 2 * K * (4 : ℝ) ^ ((n : ℝ) * (1 + ε))

def ShiftedPowerFactorialBoundAt (ε K : ℝ) : Prop :=
  ∀ (z r c : ℤ) (d n : ℕ), 1 ≤ d → z ≠ 0 → r ≠ 0 → c ≠ 0 → z ^ d + r = c * (Nat.factorial n : ℤ) →
    |(z : ℝ)| ^ d ≤ K * (|(z : ℝ)| * |(r : ℝ)| * |(c : ℝ)| * (4 : ℝ) ^ n) ^ (1 + ε)

def PowerMinusOnePowerfulPartBoundAt (ε K : ℝ) : Prop :=
  ∀ a n : ℕ, 2 ≤ a → 1 ≤ n →
    (((a ^ n - 1) / simplePrimePart (a ^ n - 1) : ℕ) : ℝ) ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n)

def SimplePrimitiveDivisorDensity (a : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * N ≤ ({n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard : ℝ)

def ConsecutivePowerfulTripleBoundAt (K : ℝ) : Prop :=
  ∀ n : ℕ, IsPowerful2 n → IsPowerful2 (n + 1) → IsPowerful2 (n + 2) → ((n + 1 : ℕ) : ℝ) ≤ K ^ 4

def ShiftedPowerRadicalInequalityAt (ε K : ℝ) : Prop :=
  ∀ (a : ℕ) (b : ℤ) (n : ℕ), 2 ≤ a → b ≠ 0 → (a : ℤ) ^ n + b ≠ 0 →
    (a : ℝ) ^ n ≤ K * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * integerRadical ((a : ℤ) ^ n + b)) ^ (1 + ε)

def ShiftedFactorialRadicalInequalityAt (ε K : ℝ) : Prop :=
  ∀ (b : ℤ) (n : ℕ), b ≠ 0 → (Nat.factorial n : ℤ) + b ≠ 0 →
    (Nat.factorial n : ℝ) ≤
      K * |(b : ℝ)| * ((4 : ℝ) ^ n * |(b : ℝ)| * integerRadical ((Nat.factorial n : ℤ) + b)) ^ (1 + ε)

def FibonacciRadicalInequalityAt (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (Nat.fib n : ℝ) ^ 2 ≤ 4 * K * (30 * (Nat.fib n : ℝ) * abcRadical (Nat.fib n)) ^ (1 + ε)

def GeometricSumPowerBoundAt (K : ℝ) : Prop :=
  ∀ x y n q : ℕ, 2 ≤ x → 2 ≤ y → 3 ≤ n → 2 ≤ q → ∑ i ∈ Finset.range n, x ^ i = y ^ q →
    (x : ℝ) ^ n ≤ (4 * K) ^ 17

def RationalPowerIntegerGapAt (ε K : ℝ) : Prop :=
  ∀ (a b k : ℕ) (q : ℤ), 2 ≤ b → b < a → a.Coprime b → 1 ≤ k →
    (a : ℝ) ^ (-((k : ℝ) * ε)) / (K * (2 * (a : ℝ) * b) ^ (1 + ε)) ≤
      |((a : ℝ) / b) ^ k - q| ^ (1 + ε)

def EqualRadicalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → abcRadical a = abcRadical (a + b) → ((a + b : ℕ) : ℝ) ≤ K * (b : ℝ) ^ (2 + ε)

def AbcSmoothBound (ε K : ℝ) : Prop :=
  ∀ a b y : ℕ, 0 < a → 0 < b → a.Coprime b → (∀ p : ℕ, p.Prime → p ∣ a * b * (a + b) → p ≤ y) →
    ((a + b : ℕ) : ℝ) ≤ K * (4 : ℝ) ^ ((y : ℝ) * (1 + ε))

def PrimePowerDivisorSumBoundAt (ε K : ℝ) : Prop :=
  ∀ v w t p : ℕ, 0 < v → 0 < w → v.Coprime w → p.Prime → p ^ t ∣ w →
    ((v + w : ℕ) : ℝ) ≤ K * ((abcRadical (v * (v + w)) : ℝ) * p * ((w : ℝ) / (p : ℝ) ^ t)) ^ (1 + ε)

def IntegerAbcOfNaturalAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → IntegerAbcInequalityAt ε K

def WeightedPowerGapOfIntegerAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K → WeightedPowerGapInequalityAt ε K

def WeightedFullTripleOfIntegerAbc : Prop :=
  NaturalRadicalProperties → KFullRadicalPowerBound → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K → WeightedFullTripleInequalityAt ε K

def RadicalTripleBoundOfNaturalAbc : Prop := NaturalRadicalProperties → ∀ K : ℝ, AbcInequalityAt (1 / 2) K →
    MatchingRadicalTripleBoundAt K

def FactorialSquareBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → SmoothRadicalBound → ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → FactorialPlusOneSquareBoundAt ε K

def PowerFactorialBoundOfIntegerAbc : Prop :=
  NaturalRadicalProperties → SmoothRadicalBound → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K →
    ShiftedPowerFactorialBoundAt ε K

def PowerfulPartBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → KFullRadicalPowerBound → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → AbcInequalityAt ε K →
      PowerMinusOnePowerfulPartBoundAt ε K

def PowerfulTripleBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → KFullRadicalPowerBound → ∀ K : ℝ, AbcInequalityAt (1 / 6) K → ConsecutivePowerfulTripleBoundAt K

def ShiftedPowerBoundOfIntegerAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K → ShiftedPowerRadicalInequalityAt ε K

def ShiftedFactorialBoundOfIntegerAbc : Prop :=
  NaturalRadicalProperties → SmoothRadicalBound → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K → ShiftedFactorialRadicalInequalityAt ε K

def FibonacciBoundOfIntegerAbc : Prop :=
  NaturalRadicalProperties → FibonacciLucasSquareIdentity → ∀ ε K : ℝ, 0 < ε → IntegerAbcInequalityAt ε K →
      FibonacciRadicalInequalityAt ε K

def GeometricSumBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → ∀ K : ℝ, AbcInequalityAt (1 / 17) K → GeometricSumPowerBoundAt K

def RationalPowerGapOfIntegerAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → 1 ≤ K → IntegerAbcInequalityAt ε K → RationalPowerIntegerGapAt ε K

def EqualRadicalBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → EqualRadicalInequalityAt ε K

def SmoothSumBoundOfNaturalAbc : Prop :=
  SmoothRadicalBound → ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → AbcSmoothBound ε K

def PrimePowerSumBoundOfNaturalAbc : Prop :=
  NaturalRadicalProperties → ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → PrimePowerDivisorSumBoundAt ε K

def AbcEquivalenceOfRadicalCompatibility : Prop := NaturalRadicalCompatibility → AbcFormulationEquivalence

def CubeSquareGapOfWeightedPowerGap : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, WeightedPowerGapInequalityAt ε K) → CubeSquareGapBound

def PowerDifferenceFiniteOfWeightedGap : Prop := (∃ K, WeightedPowerGapInequalityAt (1 / 11) K) → WeightedPowerDifferenceFiniteness

def PerfectPowerGapOfWeightedPowerGap : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, WeightedPowerGapInequalityAt ε K) → PerfectPowerGapBound

def FermatCatalanOfFullTripleBound : Prop := ReciprocalTripleGap → (∃ K, WeightedFullTripleInequalityAt (1 / 83) K) →
    WeightedFermatCatalanFiniteness

def HighPowerSumFiniteOfFermatCatalan : Prop := WeightedFermatCatalanFiniteness → PrimitiveHighPowerSumFiniteness

def AsymptoticFermatOfFullTripleBound : Prop := (∃ K, WeightedFullTripleInequalityAt (1 / 6) K) → AsymptoticWeightedFermat

def RadicalBlockUniquenessOfTripleBound : Prop := (∃ K, MatchingRadicalTripleBoundAt K) → RadicalBlockUniqueness

def FactorialSquareFiniteOfBound : Prop := (∃ ε K : ℝ, FactorialPlusOneSquareBoundAt ε K) → FactorialPlusOneSquareFiniteness

def PolynomialFactorialFiniteOfBounds : Prop :=
  PolynomialDepressionIdentity → FactorialPowerIndexBound → (∀ ε : ℝ, 0 < ε → ∃ K, ShiftedPowerFactorialBoundAt ε K) →
    PolynomialFactorialFiniteness

def PrimitiveDensityOfPowerfulPartBound : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, PowerMinusOnePowerfulPartBoundAt ε K) → ∀ a : ℕ, 2 ≤ a → SimplePrimitiveDivisorDensity a

def NonWieferichCountOfPrimitiveDensity : Prop :=
  SimpleDivisorNonWieferich → (∀ a : ℕ, 2 ≤ a → SimplePrimitiveDivisorDensity a) → NonWieferichPrimeCountLowerBound

def PowerfulTripleFiniteOfBound : Prop := (∃ K, ConsecutivePowerfulTripleBoundAt K) → ConsecutivePowerfulTripleFiniteness

def ShiftedPowerRadicalLowerOfInequality : Prop := (∀ ε : ℝ, 0 < ε → ∃ K, ShiftedPowerRadicalInequalityAt ε K) →
    ShiftedPowerRadicalLowerBound

def PowerfulPowerFiniteOfRadicalLower : Prop := KFullRadicalPowerBound → ShiftedPowerRadicalLowerBound → PowerfulShiftedPowerFiniteness

def PowerfulFactorialFiniteOfBound : Prop :=
  KFullRadicalPowerBound → (∃ K, ShiftedFactorialRadicalInequalityAt (1 / 4) K) → PowerfulShiftedFactorialFiniteness

def FibonacciRadicalLowerOfInequality : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, FibonacciRadicalInequalityAt ε K) → FibonacciRadicalLowerBound

def PowerfulFibFiniteOfRadicalLower : Prop := KFullRadicalPowerBound → FibonacciRadicalLowerBound → PowerfulFibonacciFiniteness

def SimpleFibPrimesOfRadicalLower : Prop := KFullRadicalPowerBound → FibonacciRadicalLowerBound → InfiniteSimpleFibonacciPrimeDivisors

def GeometricSumPowerFiniteOfBound : Prop := (∃ K, GeometricSumPowerBoundAt K) → GeometricSumPowerFiniteness

def ThreeHalvesGapOfRationalPowerGap : Prop := (∃ K, 0 < K ∧ RationalPowerIntegerGapAt (1 / 4) K) → ThreeHalvesPowerIntegerGap

def ThreePowerRemainderOfThreeHalvesGap : Prop := ThreeHalvesPowerIntegerGap → ThreePowerQuotientRemainderBound

def EqualRadicalGapOfInequality : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K, EqualRadicalInequalityAt ε K) → EqualRadicalGapBound

def SmoothCoprimeSumOfInequality : Prop := (∃ ε K : ℝ, 0 < ε ∧ AbcSmoothBound ε K) → SmoothCoprimeSumBound

def LargePrimeFactorOfRadicalAndDivisors : Prop := DivisorCountSubpowerBound2 → ShiftedPowerRadicalLowerBound →
    PowerMinusOneLargePrimeFactor

end ArithmeticResults
