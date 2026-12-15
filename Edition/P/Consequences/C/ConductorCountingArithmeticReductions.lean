/- Reading edition
Defines reductions from normalized coprime pair identities, radical estimates and fiber
counts to explicit conductor and height bounds, including computability of the resulting
constants.
-/

module
public import P.Consequences.C.ConditionalDiscriminantCountingBounds

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

def NormalizedAbcPairIdentities : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → discriminantForm A B ≠ 0 →
    0 < (normalizedAbcPair A B).1 ∧ 0 < (normalizedAbcPair A B).2 ∧
    (normalizedAbcPair A B).1.Coprime (normalizedAbcPair A B).2 ∧
    ((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2) * discriminantTermGcd A B =
      max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (discriminantForm A B).natAbs ∧
    (normalizedAbcPair A B).1 * (normalizedAbcPair A B).2 * ((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2) *
      discriminantTermGcd A B ^ 3 = 4 * A.natAbs ^ 3 * (27 * B.natAbs ^ 2) * (discriminantForm A B).natAbs

def IntegralAbcRadicalBound : Prop :=
  ∀ A B : ℤ, IsMinimalPair A B → A ≠ 0 → B ≠ 0 → discriminantForm A B ≠ 0 →
    abcRadical ((normalizedAbcPair A B).1 * (normalizedAbcPair A B).2 * ((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2)) *
        discriminantTermGcd A B * omittedCommonPrimeProduct A B ≤
      twoThreePowerFactor * conductorAwayFromTwoThree A B * A.natAbs * B.natAbs

def IntegralRadicalFromPairIdentities : Prop := NormalizedAbcPairIdentities → IntegralAbcRadicalBound

def HeightScaledAbcRadicalBound : Prop :=
  ∀ A B : ℤ, IsMinimalPair A B → A ≠ 0 → B ≠ 0 → discriminantForm A B ≠ 0 →
    (abcRadical ((normalizedAbcPair A B).1 * (normalizedAbcPair A B).2 * ((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2)) :
        ℝ) * omittedCommonPrimeProduct A B ≤
      twoThreePowerFactor * conductorAwayFromTwoThree A B * (((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2 : ℕ) : ℝ) *
        (coefficientHeight A B : ℝ) ^ (-(1 : ℝ) / 6) ∧
    (normalizedAbcPair A B).1 + (normalizedAbcPair A B).2 ≤ 31 * coefficientHeight A B

def ScaledRadicalFromIntegralBound : Prop := NormalizedAbcPairIdentities → IntegralAbcRadicalBound → HeightScaledAbcRadicalBound

def AbcPairSumBound (K : ℕ → ℕ) : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (abcRadical (a * b * (a + b)) : ℝ) ≤ L * ((a + b : ℕ) : ℝ) ^ ((5 : ℝ) / 6) →
    ((a + b : ℕ) : ℝ) ≤ (K 34 : ℝ) ^ 7 * L ^ 8

def PairSumFromHeightConductor : Prop := ∀ K : ℕ → ℕ, ReciprocalNaturalInequalities K → AbcPairSumBound K

def MinimalPairFiberCardBound : Prop :=
  ∀ (a b s : ℕ) (F : Finset (ℤ × ℤ)),
    (∀ q ∈ F, IsMinimalPair q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      normalizedAbcPair q.1 q.2 = (a, b) ∧ omittedCommonPrimeProduct q.1 q.2 = s) →
    F.card ≤ 6 * 2 ^ (6 * a * b * (a + b)).primeFactors.card

def FiberBoundFromPairIdentities : Prop := NormalizedAbcPairIdentities → MinimalPairFiberCardBound

def DistinctPrimePowerBound : Prop :=
  ∀ n m : ℕ, 1 ≤ m →
    (2 : ℝ) ^ m.primeFactors.card ≤ primeFactorPowerConstant n * (m : ℝ) ^ (1 / ((n : ℝ) + 1))

def FixedPrimeProductCountFamily (K C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z → ∀ s : ℕ, 1 ≤ s → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsLargeHeightConductorPair X Z q.1 q.2 ∧ omittedCommonPrimeProduct q.1 q.2 = s) →
    (S.card : ℝ) ≤
      fixedPrimeProductConstant K C n * X ^ (1 + 1 / (2 * ((n : ℝ) + 1))) * Z ^ (-(1 : ℝ) / 6) / s

def FixedPrimeProductCountReduction : Prop :=
  HeightScaledAbcRadicalBound → MinimalPairFiberCardBound → DistinctPrimePowerBound → ∀ K C : ℕ → ℕ, ReciprocalNaturalInequalities K →
    AbcPairSumBound K → CoprimeRadicalCountFamily C → FixedPrimeProductCountFamily K C

def LargeHeightFromFixedProductCounts : Prop :=
  HeightScaledAbcRadicalBound → ∀ K C : ℕ → ℕ, AbcPairSumBound K → FixedPrimeProductCountFamily K C →
    LargeHeightCountFamily (largeHeightCountConstant K C)

def ZeroCoefficientCountBound : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ (q.1 = 0 ∨ q.2 = 0) ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X) →
    (S.card : ℝ) ≤ zeroCoefficientCountConstant n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1))

def ZeroCoefficientFromPrimePowerBound : Prop := DistinctPrimePowerBound → ZeroCoefficientCountBound

def SmallCoefficientHeightCount : Prop :=
  ∀ Z : ℝ, 1 ≤ Z → ∀ S : Finset (ℤ × ℤ), (∀ q ∈ S, (coefficientHeight q.1 q.2 : ℝ) ≤ Z) →
    (S.card : ℝ) ≤ 9 * Z ^ ((5 : ℝ) / 6)

def ConductorCountByHeightSplit : Prop :=
  ∀ C : ℕ → ℕ, LargeHeightCountFamily C → ZeroCoefficientCountBound → SmallCoefficientHeightCount →
      ConductorCountFamily (augmentedCountingBound C)

def JHeightByCoefficientHeight : Prop :=
  ∀ A B : ℤ, discriminantForm A B ≠ 0 → jInvariantHeight A B ≤ 6912 * coefficientHeight A B

def JHeightCountFromCoefficientBounds : Prop :=
  ∀ C₁ C₂ : ℕ → ℕ, LargeHeightCountFamily C₁ → ConductorCountFamily C₂ → JHeightByCoefficientHeight →
    LargeJHeightCountFamily (jHeightCountConstant C₁ C₂)

def CountingConstantsComputable : Prop :=
  ∀ K C : ℕ → ℕ, Computable K → Computable C →
    Computable (largeHeightCountConstant K C) ∧ Computable (augmentedCountingBound (largeHeightCountConstant K C)) ∧
    Computable (jHeightCountConstant (largeHeightCountConstant K C) (augmentedCountingBound (largeHeightCountConstant K C))) ∧
    Computable (discriminantErrorConstant (largeHeightCountConstant K C))

end ArithmeticResults.DiscriminantCounting
