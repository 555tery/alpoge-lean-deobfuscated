/- Reading edition
Defines quantitative lower bounds for squarefree polynomial values and distinct square
classes, then combines the counting and extraction implications.
-/

module
public import P.Consequences.S.SquarefreeValuesAndDistinctSquareClasses
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

namespace ArithmeticResults

open Polynomial PolynomialSieveBounds

def squarefreeValueThreshold (K : ℕ → ℕ → ℕ → ℕ) (d H : ℕ) : ℕ :=
  2 * powerFreeExistenceThreshold K d H 2 + 4

def squarefreeDensityDenominator (d H : ℕ) : ℕ := 16 * 4 ^ (2 * densityPrimeCutoff d H)

open scoped Classical in
def SquarefreeValueCountBound (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) → ∀ N : ℕ, N₀ f.natDegree H ≤ N →
      (N : ℝ) / D f.natDegree H ≤
        ((Finset.Icc 1 N).filter fun n : ℕ ↦ IsPowerFree 2 (f.eval (n : ℤ))).card

def DistinctSquareClassCountBound (N₀ D : ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → ∀ H : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) → (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
      ∀ N : ℕ, N₀ f.natDegree H ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
        (N : ℝ) / D f.natDegree H ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
          ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def EstimatesToSquareClassCount : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, PowerFreeIntervalCountBound (powerFreeIntervalThreshold K) →
    PowerFreeDensityLowerBound →
      DistinctSquareClassCountBound (squarefreeValueThreshold K) fun d H ↦ d * squarefreeDensityDenominator d H

def EstimatesToSquarefreeCount : Prop :=
  ∀ K : ℕ → ℕ → ℕ → ℕ, PowerFreeIntervalCountBound (powerFreeIntervalThreshold K) →
    PowerFreeDensityLowerBound →
      SquarefreeValueCountBound (squarefreeValueThreshold K) squarefreeDensityDenominator

def SquarefreeCountToSquareClassCount : Prop :=
  ∀ N₀ D : ℕ → ℕ → ℕ, SquarefreeValueCountBound N₀ D →
    DistinctSquareClassCountBound N₀ fun d H ↦ d * D d H

theorem square_class_count_of_estimates (hL : EstimatesToSquarefreeCount)
    (hQ : SquarefreeCountToSquareClassCount) : EstimatesToSquareClassCount :=
  fun K hI hD ↦ hQ _ _ (hL K hI hD)

end ArithmeticResults
