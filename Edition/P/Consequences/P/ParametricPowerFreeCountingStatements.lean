/- Reading edition
Defines quantitative power-free and squarefree counting and existence statements, their
computational requirements, and the implications connecting them to radical, sieve, and
Euler product estimates.
-/

module
public import P.Consequences.E.ExplicitUnivariateSieveConstants

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real ArithmeticResults

def PowerFreeIntervalCountBound (N₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ a b N L : ℕ, N₀ f.natDegree H k a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
      |(powerFreeIntervalCount f k N L : ℝ) - powerFreeDensity2 f k * L| ≤
        (L : ℝ) / ((b : ℝ) + 1)

def PowerFreeCountFromRadical : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K →
    PowerFreeIntervalCountBound (powerFreeIntervalThreshold K)

def PowerFreeDensityLowerBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      powerFreeDensityLowerBound f.natDegree H k ≤ powerFreeDensity2 f k

def PowerFreeDyadicExistence (N₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H k ≤ N →
        ∃ m : ℤ, (N : ℤ) < m ∧ m ≤ 2 * N ∧ IsPowerFree k (f.eval m)

def DyadicExistenceFromRadical : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K →
    PowerFreeDyadicExistence (powerFreeExistenceThreshold K)

open scoped Classical in
def SquarefreeIntervalCountBound (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b N L : ℕ, N₀ a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
    |(#{m ∈ Ioc N (N + L) | Squarefree m} : ℝ) - 6 / π ^ 2 * (L : ℝ)| ≤
      (L : ℝ) / ((b : ℝ) + 1)

def SquarefreeCountFromRadical : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K →
    SquarefreeIntervalCountBound (squarefreeIntervalThreshold K)

def SquarefreeIntervalExistence (N₀ : ℕ → ℕ) : Prop :=
  ∀ a N L : ℕ, N₀ a ≤ N → N ≤ L ^ (a + 1) → L ≤ N → ∃ m ∈ Ioc N (N + L), Squarefree m

def SquarefreeExistenceFromRadical : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K →
    SquarefreeIntervalExistence (fun a => squarefreeIntervalThreshold K a 1)

def UnivariateThresholdComputability : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ =>
        powerFreeIntervalThreshold K x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∧
      Computable (fun x : ℕ × ℕ × ℕ => powerFreeExistenceThreshold K x.1 x.2.1 x.2.2) ∧
      Computable (fun x : ℕ × ℕ => squarefreeIntervalThreshold K x.1 x.2)

def BoundedDerivativeBezout : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∃ (u v : ℤ[X]) (D : ℤ), D ≠ 0 ∧ |D| ≤ (univariateBezoutBound f.natDegree H : ℤ) ∧
      u * f + v * derivative f = Polynomial.C D

def ShiftedProductSizeBound : Prop :=
  ∀ (f : ℤ[X]) (H J l : ℕ), f ≠ 0 → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (translatedPolynomialProduct f J l).natDegree = J * f.natDegree ∧
      ∑ i ∈ range (J * f.natDegree + 1), |((translatedPolynomialProduct f J l).coeff i : ℝ)| ≤
        translatedProductHeight f.natDegree H J l

def ShiftedProductSeparability : Prop :=
  ∀ (f : ℤ[X]) (H J : ℕ), (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ((translatedPolynomialProduct f J (translationStep H)).map (Int.castRingHom ℚ)).Separable

open scoped Classical in
def ShiftedLargeSquareBound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ (J : ℕ) (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * translationStep H : ℕ)) ≠ 0) →
        P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
            (p : ℤ) ^ 2 ∣ f.eval (m + (i * translationStep H : ℕ))} ≤
          translatedProductRadicalConstant K f.natDegree H J * (|(m : ℝ)| + 1) ^ 2

def ShiftedSquareBoundFromProductBounds : Prop :=
  ShiftedProductSizeBound → ShiftedProductSeparability → ShiftedLargeSquareBound

def PowerFreeEulerTailBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ k : ℕ, 2 ≤ k → ∀ z : ℕ, univariateBezoutBound f.natDegree H + f.natDegree ≤ z →
      0 ≤ (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - powerFreeDensity2 f k ∧
        (∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)) - powerFreeDensity2 f k ≤
          (f.natDegree : ℝ) / z

def EulerTailFromBezoutAndRoots : Prop := BoundedDerivativeBezout → GoodPrimePowerRootCountBound → PowerFreeEulerTailBound

open scoped Classical in
def FinitePrimeSieveCountBound : Prop :=
  ∀ (f : ℤ[X]) (k z N L : ℕ),
    |(#{m ∈ Ioc (N : ℤ) (N + L) | ∀ p ∈ (range (z + 1)).filter Nat.Prime,
          ¬ (p : ℤ) ^ k ∣ f.eval m} : ℝ) -
        L * ∏ p ∈ (range (z + 1)).filter Nat.Prime,
          (1 - (residueRootCount f (p ^ k) : ℝ) / (p : ℝ) ^ k)| ≤ 4 ^ (k * z)

open scoped Classical in
def LargeSquareIntervalBound : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, IntegerEvaluationRadicalBound K → ∀ f : ℤ[X],
    (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      ∀ a b N L : ℕ, univariateSquareTailThreshold K f.natDegree H a b ≤ N → N ≤ L ^ (a + 1) → L ≤ N →
        (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ univariatePrimeCutoff f.natDegree H b < p ∧
            (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ (L : ℝ) / (3 * ((b : ℝ) + 1))

def LargeSquareBoundFromShiftEstimates : Prop :=
  BoundedDerivativeBezout → MediumPrimeSquareCountBound → ArithmeticProgressionCountingBound → ShiftedLargeSquareBound →
    LargeSquareIntervalBound

def PowerFreeCountFromSieveEstimates : Prop :=
  PowerFreeEulerTailBound → FinitePrimeSieveCountBound → LargeSquareIntervalBound → PowerFreeCountFromRadical

def DensityLowerBoundFromBezoutAndRoots : Prop :=
  BoundedDerivativeBezout → GoodPrimePowerRootCountBound → PowerFreeDensityLowerBound

def DyadicExistenceFromCountAndDensity : Prop :=
  PowerFreeCountFromRadical → PowerFreeDensityLowerBound → DyadicExistenceFromRadical

def SquarefreeCountFromPowerFreeCount : Prop :=
  PowerFreeCountFromRadical → SquarefreeDensityOfX2 → SquarefreeCountFromRadical

def SquarefreeExistenceFromCount : Prop :=
  SquarefreeCountFromRadical → SquarefreeExistenceFromRadical

end ArithmeticResults.PolynomialSieveBounds
