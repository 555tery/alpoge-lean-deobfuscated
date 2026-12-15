/- Reading edition
Defines short-interval and multivariable power-free density statements and their
reductions to local root counts, periodic counting, large prime square estimates, and
radical bounds.
-/

module
public import P.Consequences.P.PowerFreePolynomialValueDensities

@[expose] public section

noncomputable section

namespace ArithmeticResults

open Polynomial Finset Real Filter Topology

def PowerFreeDensityInShortIntervals : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    UniformPowerFreeIntervalAsymptotic f k

def ShortIntervalDensityOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → PowerFreeDensityInShortIntervals

def PowerFreeDensityPositiveIff : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < univariatePowerFreeDensity f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def InfinitelyManyPowerFreeValues : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | IsPowerFree k (f.eval m)}.Infinite

def InfinitePowerFreeOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → InfinitelyManyPowerFreeValues

open scoped Classical in
def SquarefreeDensityInShortIntervals : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def ShortIntervalSquarefreeOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → SquarefreeDensityInShortIntervals

def MultivariablePowerFreeDensity : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → UniformPowerFreeBoxAsymptotic F k

def MultivariableDensityOfSharpHeight : Prop := UniformSeparablePolynomialHeightBound → MultivariablePowerFreeDensity

def LocalDensityProductConvergence : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => powerFreePartialProduct F k z) atTop (𝓝 (powerFreeDensity F k))

def PowerFreeResidueBoxCount : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * powerFreePartialProduct F k z

open scoped Classical in
def PeriodicBoxCountEstimate : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def BoxDensityOfLargePrimeTail : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → UniformLargeSquareBoxBound F → UniformPowerFreeBoxAsymptotic F k

def BoxDensitySieveReduction : Prop :=
  LocalDensityProductConvergence → PowerFreeResidueBoxCount → PeriodicBoxCountEstimate → BoxDensityOfLargePrimeTail

def SeparableDerivativeBezoutIdentity : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def GoodPrimePowerRootBound : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      univariateResidueZeroCount f (p ^ k) ≤ f.natDegree

open scoped Classical in
def MediumPrimeSquareCountBound : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def MediumPrimeCountOfRootBound : Prop := GoodPrimePowerRootBound → MediumPrimeSquareCountBound

def ShiftedSetCountingInequality : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def ShiftedLargePrimeSquareBound : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def ShiftedSquareBoundOfRadicalBound : Prop := PolynomialValueRadicalLowerBound → ShiftedLargePrimeSquareBound

def UnivariateLargePrimeSquareTail : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → UniformLargeSquareIntervalBound f

def LargePrimeSquareTailReduction : Prop :=
  SeparableDerivativeBezoutIdentity → MediumPrimeSquareCountBound → ShiftedSetCountingInequality → ShiftedLargePrimeSquareBound → UnivariateLargePrimeSquareTail

def UnivariateBoxDensityTransfer : Prop :=
  ∀ f : ℤ[X], (UniformLargeSquareIntervalBound f → UniformLargeSquareBoxBound (toOneVarMvPolynomial f)) ∧
    ∀ k : ℕ, 1 ≤ k → UniformPowerFreeBoxAsymptotic (toOneVarMvPolynomial f) k → UniformPowerFreeIntervalAsymptotic f k

def DensityPositivityOfBezoutAndRoots : Prop :=
  SeparableDerivativeBezoutIdentity → GoodPrimePowerRootBound → PowerFreeDensityPositiveIff

def SquarefreeDensityEqSixDivPiSq : Prop := univariatePowerFreeDensity X 2 = 6 / π ^ 2

def ShortIntervalDensityOfBoxDensity : Prop :=
  BoxDensityOfLargePrimeTail → UnivariateBoxDensityTransfer → UnivariateLargePrimeSquareTail → PowerFreeDensityInShortIntervals

def InfinitePowerFreeOfPositiveDensity : Prop :=
  PowerFreeDensityInShortIntervals → PowerFreeDensityPositiveIff → InfinitelyManyPowerFreeValues

def SquarefreeIntervalsOfPowerFreeDensity : Prop :=
  PowerFreeDensityInShortIntervals → SquarefreeDensityEqSixDivPiSq → SquarefreeDensityInShortIntervals

end ArithmeticResults
