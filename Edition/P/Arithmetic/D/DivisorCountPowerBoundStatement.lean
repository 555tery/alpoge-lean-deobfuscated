/- Reading edition
States an explicit divisor bound asserting the number of divisors of s is at most
(4n+5)^(2^(2n+2)) times s^(1/(2n+2)) for every n.
-/

module
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2

def equalDegreeTwentyFourSummand (n : ℕ) : ℕ := (4 * n + 5) ^ 2 ^ (2 * n + 2)

def DivisorCountPowerBound : Prop := ∀ n s : ℕ, 1 ≤ s →
  (s.divisors.card : ℝ) ≤ equalDegreeTwentyFourSummand n * (s : ℝ) ^ (1 / (2 * n + 2) : ℝ)

end ArithmeticCore.IntegralPointCounting2
