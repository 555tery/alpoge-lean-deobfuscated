/- Reading edition
Defines multiplicativity, prime power coefficient formulas, weighted summability bounds,
Euler product convergence rates, and implications connecting these estimates to conductor
counting.
-/

module
public import P.Consequences.C.ConductorSieveAndTruncationStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting

def SieveCoefficientMultiplicativity : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f →
    weightedResidueAverage f 0 = 0 ∧ weightedResidueAverage f 1 = 1 ∧
    ∀ m n : ℕ, m.Coprime n → weightedResidueAverage f (m * n) = weightedResidueAverage f m * weightedResidueAverage f n

def MultiplicativityFromResidueAverages : Prop :=
  CoprimeAverageMultiplicativity → GlobalSievePeriodicity → SieveWeightBounds → SieveCoefficientMultiplicativity

def LargePrimeLocalWeightExpansion : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ,
    (localSignedWeight p 1 A B : ℝ) =
      -(realIndicator (HasUnitAAndDiscriminantDivisibility p 2 A B) + realIndicator (HasCoefficientDivisibility p 1 2 A B)) ∧
    localSignedWeight p 2 A B = 0 ∧
    ∀ k : ℕ, 1 ≤ k → (localSignedWeight p (k + 2) A B : ℝ) =
      realIndicator (HasUnitAAndDiscriminantDivisibility p (k + 1) A B) - realIndicator
          (HasUnitAAndDiscriminantDivisibility p (k + 2) A B) +
      (if 5 ≤ k then
        realIndicator (HasScaledDiscriminantDivisibility p (k - 4) A B) - realIndicator (HasScaledDiscriminantDivisibility p (k - 3) A B)
      else 0) + exceptionalExcessWeight p A B k

def LargePrimeCoefficientFormula : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    weightedResidueAverage f p = -1 / (p : ℝ) ^ 2 ∧
    ∀ k : ℕ, weightedResidueAverage f (p ^ (k + 2)) = positiveExcessDensity p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6)

def LargePrimeFormulaFromDensities : Prop := LargePrimeLocalWeightExpansion → UnitADiscriminantDensity →
    CoefficientDivisibilityDensity → ScaledUnitADiscriminantDensity → LargePrimeCoefficientFormula

def LargePrimeSeriesEvaluation : Prop :=
  ∀ p : ℕ, 5 ≤ p →
    (∀ k : ℕ, 0 ≤ positiveExcessDensity p k ∧ positiveExcessDensity p k ≤ 3 / (p : ℝ) ^ (k + 1)) ∧
    HasSum (fun k : ℕ => positiveExcessDensity p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6))
      (largePrimeEulerFactor p - 1 + 1 / (p : ℝ) ^ 2) ∧ 1 ≤ largePrimeEulerFactor p

def SmallPrimeCoefficientBounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    weightedResidueAverage f p = -1 ∧ (∀ k : ℕ, weightedResidueAverage f (p ^ (k + 2)) = smallPrimeValuationTerm f p k) ∧
    (∀ k : ℕ, 0 ≤ smallPrimeValuationTerm f p k ∧
      smallPrimeValuationTerm f p k ≤ (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6)) ∧ 0 < smallPrimeValuationTerm f p 0

def SmallPrimeBoundsFromDensity : Prop := SmallPrimePrimitiveDensityBound → SmallPrimeCoefficientBounds

def LargePrimeEulerFactorBounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), p.Prime → 5 ≤ p →
    HasSum (fun e : ℕ => weightedResidueAverage f (p ^ e)) (largePrimeEulerFactor p) ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |weightedResidueAverage f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      1 + 20 * (p : ℝ) ^ (-(13 : ℝ) / 12)

def LargePrimeFactorFromSeries : Prop := LargePrimeCoefficientFormula → LargePrimeSeriesEvaluation → LargePrimeEulerFactorBounds

def SmallPrimeEulerFactorBounds : Prop :=
  ∀ (f : ℕ → ℤ → ℤ → ℕ) (p : ℕ), (p = 2 ∨ p = 3) →
    HasSum (fun e : ℕ => weightedResidueAverage f (p ^ e)) (smallPrimeEulerFactor f p) ∧ 0 < smallPrimeEulerFactor f p ∧
    ∀ E : ℕ, ∑ e ∈ Finset.range E, |weightedResidueAverage f (p ^ e)| * ((p : ℝ) ^ e) ^ ((1 : ℝ) / 36) ≤
      (p : ℝ) ^ 17

def SmallPrimeFactorFromCoefficients : Prop := SmallPrimeCoefficientBounds → SmallPrimeEulerFactorBounds

def WeightedCoefficientSumBound : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f → ∀ N : ℕ,
    ∑ n ∈ Finset.Icc 1 N, |weightedResidueAverage f n| * (n : ℝ) ^ ((1 : ℝ) / 36) ≤ fixedCountingBound

def WeightedSumFromLocalBounds : Prop :=
  SieveCoefficientMultiplicativity → DivisorSumEulerProduct → LargePrimeEulerFactorBounds → SmallPrimeEulerFactorBounds →
      WeightedCoefficientSumBound

def EulerProductApproximation : Prop :=
  ∀ f : ℕ → ℤ → ℤ → ℕ, IsStableAtTwoAndThree f →
    Multipliable (fun p : Nat.Primes => conductorLocalFactor f p) ∧ ∀ Y : ℝ, 1 ≤ Y →
      |∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, weightedResidueAverage f n - ∏' p : Nat.Primes, conductorLocalFactor f p| ≤
        fixedCountingBound * Y ^ (-(1 : ℝ) / 36)

def EulerProductFromWeightedSum : Prop :=
  SieveCoefficientMultiplicativity → WeightedCoefficientSumBound → LargePrimeEulerFactorBounds →
      SmallPrimeEulerFactorBounds → EulerProductApproximation

def MainConstantFromEulerFactors : Prop :=
  EulerProductApproximation → LargePrimeSeriesEvaluation → SmallPrimeEulerFactorBounds → DiscriminantVolumeScaling →
      EulerProductConvergenceAndPositivity

def CountEstimateFromEulerProduct : Prop :=
  EulerProductApproximation → DiscriminantVolumeScaling → ∀ C₁ C₂ : ℕ → ℕ, ConductorCountFamily C₂ → PrimitiveLargeACount C₁ →
    TruncatedConductorCountEstimate C₁ C₂ → ModelCountErrorFamily (explicitCountingErrorBound C₁ C₂)

def CountConclusionFromPositiveConstant : Prop :=
  0 < conductorCountingConstant → ClassCountPowerSaving → ClassCountAsymptotic

def FinalCountImplication : Prop := CountingConstantsComputable → CountingErrorBoundComputability

end ArithmeticResults.ConductorCount2
