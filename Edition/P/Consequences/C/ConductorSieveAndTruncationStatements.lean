/- Reading edition
Defines the conductor sieve identity, support and periodicity estimates, primitive scaling
reductions, exceptional pair bounds, and error estimates for truncated conductor counts.
-/

module
public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

def DiscriminantFactorizationIdentities : Prop :=
  ∀ A B : ℤ, discriminantForm A B ≠ 0 →
    conductorAwayFromTwoThree A B * discriminantToLargeConductorRatio A B = (discriminantForm A B).natAbs ∧
    ∀ p : ℕ, p.Prime → (discriminantToLargeConductorRatio A B).factorization p = excessDiscriminantExponent p A B ∧
      excessDiscriminantExponent p A B + largePrimeConductorExponent p A B = discriminantFactorValuation p A B ∧
      (conductorAwayFromTwoThree A B).factorization p = largePrimeConductorExponent p A B ∧
      (5 ≤ p → (IsLocalCorrectionPrime p A B ↔ 1 ≤ excessDiscriminantExponent p A B))

def SieveWeightBounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (A B : ℤ), |signedWeight n A B| ≤ 1 ∧
    (1 ≤ n → 0 < discriminantScale2 f n A B ∧ discriminantScale2 f n A B ≤ n)

def LocalSievePeriodicity : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ p : ℕ, p.Prime → ∀ e : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)] → B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)] →
      localSignedWeight p e A B = localSignedWeight p e A' B' ∧
      (localSignedWeight p e A B ≠ 0 → localDiscriminantScale f p e A B = localDiscriminantScale f p e A' B')

def GlobalSievePeriodicity : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ n : ℕ,
    ∀ A B A' B' : ℤ, A ≡ A' [ZMOD (n : ℤ) ^ 6] → B ≡ B' [ZMOD (n : ℤ) ^ 6] →
      signedWeight n A B = signedWeight n A' B' ∧
      (signedWeight n A B ≠ 0 → discriminantScale2 f n A B = discriminantScale2 f n A' B')

def GlobalPeriodicityFromLocal : Prop := LocalSievePeriodicity → GlobalSievePeriodicity

def SieveSupportBound : Prop :=
  ∀ A B : ℤ, discriminantForm A B ≠ 0 →
    (∀ n : ℕ, 1 ≤ n → signedWeight n A B ≠ 0 → n ∣ 36 * (discriminantForm A B).natAbs ^ 3) ∧
    ((36 * (discriminantForm A B).natAbs ^ 3).divisors.filter fun n => signedWeight n A B ≠ 0).card ≤
      9 * 3 ^ (conductorAwayFromTwoThree A B).primeFactors.card

def SupportBoundFromFactorization : Prop := DiscriminantFactorizationIdentities → DivisorSumEulerProduct → SieveSupportBound

def SieveDivisorIdentity : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ), discriminantForm A B ≠ 0 → ∀ φ : ℝ → ℝ,
    ∑ n ∈ (36 * (discriminantForm A B).natAbs ^ 3).divisors,
        (signedWeight n A B : ℝ) * φ (discriminantScale2 f n A B) =
      realIndicator (IsMinimalPair A B) *
        φ (((|discriminantForm A B| : ℤ) : ℝ) / conductorWithLocalExponents f A B)

def SieveIdentityFromFactorization : Prop := DiscriminantFactorizationIdentities → DivisorSumEulerProduct → SieveDivisorIdentity

def PointwiseSieveTruncationBound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ Y → ∀ A B : ℤ, discriminantForm A B ≠ 0 →
    |realIndicator (IsMinimalPair A B ∧ (conductorWithLocalExponents f A B : ℝ) ≤ X) -
        ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, signedDiscriminantCutoff f X n A B| ≤
      realIndicator (HasLargeSupportedIndex f X Y A B) * (9 * 3 ^ (conductorAwayFromTwoThree A B).primeFactors.card)

def TruncationFromSieveIdentity : Prop :=
  SieveDivisorIdentity → SieveSupportBound → SieveWeightBounds → PointwiseSieveTruncationBound

def PrimitiveScalingDecomposition : Prop :=
  ∀ A B : ℤ, discriminantForm A B ≠ 0 → ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧
    B = (d : ℤ) ^ 6 * B' ∧ IsMinimalPair A' B'

def ScaledSieveSupportBounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (d : ℕ) (A' B' : ℤ), 1 ≤ d → IsMinimalPair A' B' →
    discriminantForm A' B' ≠ 0 → ∀ n : ℕ, 1 ≤ n →
      signedWeight n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 →
      n ∣ 36 * d * discriminantToLargeConductorRatio A' B' ^ 3 ∧
      discriminantScale2 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤ discriminantToLargeConductorRatio A' B'

def ScaledSupportFromFactorization : Prop := DiscriminantFactorizationIdentities → ScaledSieveSupportBounds

def SieveTailPrimitiveReduction : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, HasLargeSupportedIndex f X Y A B →
    ∃ (d : ℕ) (A' B' : ℤ), 1 ≤ d ∧ A = (d : ℤ) ^ 4 * A' ∧ B = (d : ℤ) ^ 6 * B' ∧
      IsMinimalPair A' B' ∧ discriminantForm A' B' ≠ 0 ∧
      (d : ℝ) ^ 12 * conductorAwayFromTwoThree A' B' ≤ X ∧
      Y < 36 * (d : ℝ) * (discriminantToLargeConductorRatio A' B' : ℝ) ^ 3 ∧
      (conductorAwayFromTwoThree A B).primeFactors.card ≤
        (d * conductorAwayFromTwoThree A' B').primeFactors.card

def TailReductionFromScaledSupport : Prop :=
  PrimitiveScalingDecomposition → ScaledSieveSupportBounds → DiscriminantFactorizationIdentities → SieveTailPrimitiveReduction

def PrimitiveLargeQuotientCount (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X T : ℝ, 1 ≤ X → 0 < T → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X ∧ T < discriminantToLargeConductorRatio q.1 q.2) →
    (S.card : ℝ) ≤ zeroCoefficientCountConstant n * X ^ ((1 : ℝ) / 2 + 1 / ((n : ℝ) + 1)) +
      2 * (C₁ n + C₂ n) * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * T ^ (-(1 : ℝ) / 12)

def LargeQuotientCountFromPairBounds : Prop :=
  DiscriminantFactorizationIdentities → ZeroCoefficientCountBound → ∀ C₁ C₂ : ℕ → ℕ, LargeHeightCountFamily C₁ → ConductorCountFamily C₂ →
    PrimitiveLargeQuotientCount C₁ C₂

def SieveTailCountBound (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, HasLargeSupportedIndex f X Y q.1 q.2) →
    (S.card : ℝ) ≤
      combinedCountingBound2 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def TailCountFromPrimitiveReduction : Prop :=
  SieveTailPrimitiveReduction → ∀ C₁ C₂ : ℕ → ℕ, PrimitiveLargeQuotientCount C₁ C₂ → SieveTailCountBound C₁ C₂

def SieveTailPrimeFactorWeightBound : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (n : ℕ) (X Y : ℝ), 1 ≤ X → 1 ≤ Y → ∀ A B : ℤ, HasLargeSupportedIndex f X Y A B →
    (3 : ℝ) ^ (conductorAwayFromTwoThree A B).primeFactors.card ≤
      (primeFactorPowerConstant n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1))

def TailWeightFromPrimitiveReduction : Prop := SieveTailPrimitiveReduction → DistinctPrimePowerBound → SieveTailPrimeFactorWeightBound

def PrimitiveLargeACount (C : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ X : ℝ, 1 ≤ X → ∀ S : Finset (ℤ × ℤ),
    (∀ q ∈ S, IsMinimalPair q.1 q.2 ∧ discriminantForm q.1 q.2 ≠ 0 ∧
      (conductorAwayFromTwoThree q.1 q.2 : ℝ) ≤ X ∧ X ^ 2 < ((|q.1| ^ 3 : ℤ) : ℝ)) →
    (S.card : ℝ) ≤ (zeroCoefficientCountConstant n + C n) * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1))

def LargeACountFromAxisAndTailBounds : Prop := ZeroCoefficientCountBound → ∀ C : ℕ → ℕ, LargeHeightCountFamily C → PrimitiveLargeACount C

def FixedIndexSieveSumEstimate : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ (n : ℕ) (X : ℝ), 1 ≤ n → (n : ℝ) ≤ X →
    ∀ U : Finset (ℤ × ℤ),
      (∀ q ∈ U, discriminantForm q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      (∀ q : ℤ × ℤ, discriminantForm q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
        ((|discriminantForm q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U) →
      |∑ q ∈ U, signedDiscriminantCutoff f X n q.1 q.2 - archimedeanVolumeFactor * weightedResidueAverage f n * X ^ ((5 : ℝ) / 6)| ≤
        48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3)

def FixedIndexEstimateFromResidueCount : Prop := UnsignedRegionResidueCount → GlobalSievePeriodicity →
    SieveWeightBounds → FixedIndexSieveSumEstimate

def TruncatedConductorCountEstimate (C₁ C₂ : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ (n : ℕ) (X Y : ℝ), 1 ≤ Y → Y ≤ X →
    ∀ S : Finset (ℤ × ℤ),
      (∀ q : ℤ × ℤ, q ∈ S ↔ q ∈ modelsOfConductorAtMost f X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2) →
      |(S.card : ℝ) -
          archimedeanVolumeFactor * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weightedResidueAverage f m) * X ^ ((5 : ℝ) / 6)| ≤
        48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) + 9 * (primeFactorPowerConstant n : ℝ) ^ 2 * combinedCountingBound2 C₁ C₂ n *
          X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36)

def TruncatedCountFromSieveBounds : Prop :=
  PointwiseSieveTruncationBound → FixedIndexSieveSumEstimate → TruncatedLatticeFiniteness → SieveTailPrimeFactorWeightBound →
    ∀ C₁ C₂ : ℕ → ℕ, SieveTailCountBound C₁ C₂ → TruncatedConductorCountEstimate C₁ C₂

end ArithmeticResults.ConductorCount2
