/- Reading edition
Defines positive density bounds for squarefree polynomial values and distinct nonzero
square classes, together with implications involving radical estimates and local
divisibility conditions.
-/

module
public import P.Consequences.P.PowerFreeDensityImplicationChain

@[expose] public section

namespace ArithmeticResults

open Polynomial PolynomialSieveBounds

def DistinctSquareClassDensity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ s : Finset ℕ, s ⊆ Finset.Icc 1 N ∧
      c * N ≤ s.card ∧ (∀ n ∈ s, f.eval (n : ℤ) ≠ 0) ∧
        ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ¬ IsSquare (f.eval (m : ℤ) * f.eval (n : ℤ))

def RadicalImpliesSquareClassDensity : Prop := PolynomialValueRadicalLowerBound → DistinctSquareClassDensity

open scoped Classical in
def SquarefreeValueDensity : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ 2 ∣ f.eval m) →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * N ≤ ((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card

def LocalCriteriaImplySquarefreeDensity : Prop :=
  SeparablePowerFreeIntervalAsymptotic → PositiveDensityIffLocallyPowerFree → SquarefreeValueDensity

def SquarefreeImpliesSquareClassDensity : Prop := SquarefreeValueDensity → DistinctSquareClassDensity

end ArithmeticResults
