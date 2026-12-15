/- Reading edition
Defines implications linking radical lower bounds, local root counts and large prime
square estimates to power-free densities, infinitely many admissible inputs and squarefree
short interval counts.
-/

module
public import P.Consequences.P.PowerFreeDensitiesAndBoxCounts

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real Filter Topology

def SeparablePowerFreeIntervalAsymptotic : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    PowerFreeShortIntervalAsymptotic f k

def PowerFreeAsymptoticOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → SeparablePowerFreeIntervalAsymptotic

def PositiveDensityIffLocallyPowerFree : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < powerFreeDensity2 f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def InfinitePowerFreeValues : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | IsPowerFree k (f.eval m)}.Infinite

def InfinitePowerFreeValuesOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → InfinitePowerFreeValues

open scoped Classical in
def SquarefreeShortIntervalAsymptotic2 : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def SquarefreeIntervalAsymptoticOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → SquarefreeShortIntervalAsymptotic2

def SquarefreePolynomialBoxAsymptotic : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → PowerFreeBoxAsymptotic F k

def BoxAsymptoticOfArithmeticBound : Prop := UniformSeparablePolynomialHeightBound → SquarefreePolynomialBoxAsymptotic

def LocalDensityProductConvergence : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => partialLocalDensityProduct F k z) atTop (𝓝 (powerFreeBoxDensity F k))

def SiftedResidueBoxCardinality : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * partialLocalDensityProduct F k z

open scoped Classical in
def PeriodicBoxCountingBound : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def BoxAsymptoticOfPrimeSquareTail : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → PrimeSquareBoxTailBound F → PowerFreeBoxAsymptotic F k

def BoxAsymptoticOfLocalDensityAndCounting : Prop :=
  LocalDensityProductConvergence → SiftedResidueBoxCardinality → PeriodicBoxCountingBound → BoxAsymptoticOfPrimeSquareTail

def SeparableDerivativeBezoutIdentity : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def GoodPrimePowerRootCountBound : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      residueRootCount f (p ^ k) ≤ f.natDegree

open scoped Classical in
def MediumPrimeSquareCountBound : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def MediumPrimeBoundOfRootCount2 : Prop := GoodPrimePowerRootCountBound → MediumPrimeSquareCountBound

def ArithmeticProgressionCountingBound : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def LargePrimeSquareProgressionBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def ProgressionBoundOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → LargePrimeSquareProgressionBound

def SeparablePrimeSquareTailBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → PrimeSquareIntervalTailBound f

def SeparableTailOfProgressionAndSieveBounds : Prop :=
  SeparableDerivativeBezoutIdentity → MediumPrimeSquareCountBound → ArithmeticProgressionCountingBound → LargePrimeSquareProgressionBound → SeparablePrimeSquareTailBound

def UnivariateSieveTransfer : Prop :=
  ∀ f : ℤ[X], (PrimeSquareIntervalTailBound f → PrimeSquareBoxTailBound (toUnivariateMvPolynomial f)) ∧
    ∀ k : ℕ, 1 ≤ k → PowerFreeBoxAsymptotic (toUnivariateMvPolynomial f) k → PowerFreeShortIntervalAsymptotic f k

def DensityCriterionOfBezoutAndRootCount : Prop :=
  SeparableDerivativeBezoutIdentity → GoodPrimePowerRootCountBound → PositiveDensityIffLocallyPowerFree

def SquarefreeDensityOfX2 : Prop := powerFreeDensity2 X 2 = 6 / π ^ 2

def IntervalDensityFromSquareTail : Prop :=
  BoxAsymptoticOfPrimeSquareTail → UnivariateSieveTransfer → SeparablePrimeSquareTailBound → SeparablePowerFreeIntervalAsymptotic

def InfiniteInputsFromPositiveDensity : Prop :=
  SeparablePowerFreeIntervalAsymptotic → PositiveDensityIffLocallyPowerFree → InfinitePowerFreeValues

def SquarefreeIntervalsFromDensity : Prop :=
  SeparablePowerFreeIntervalAsymptotic → SquarefreeDensityOfX2 → SquarefreeShortIntervalAsymptotic2

end ArithmeticResults.PolynomialSieveBounds
