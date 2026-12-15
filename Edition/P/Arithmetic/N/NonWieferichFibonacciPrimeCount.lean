/- Reading edition
Assuming an abc modulus and several auxiliary statements, shows that primes p with p² not
dividing the associated Fibonacci term number at least log X over 10 beyond an explicit
threshold.
-/

module
public import P.Arithmetic.F.FibonacciPrimeDensityThresholds
public import P.Consequences.A.AbcCorollariesAndEffectiveBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults ArithmeticCore.ExplicitTowerInstances

theorem non_wall_sun_sun_prime_count {K : ℕ → ℕ} (hK : naturalInequalityFamily K)
    (hFullOfEq : KFullRadicalPowerBound) (hExistence6 : FibSimplePartBoundWithoutPrimitive) (exponentialPolynomialHeight :
        ReciprocalPrimeFactorLevelBound)
    (hStripGrowth2 : FibGoldenRatioBounds)
    (hSigmaIntegral : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsSimplePrimitiveFibDivisor p n →
      ¬ p ^ 2 ∣ Nat.fib (fibPrimeIndex p))
    (h₁ : fibQuotientBoundFromInequality) (h₂ : fibIndexDensityFromQuotient)
    (h₃ : FibPrimeCountFromIndexDensity) :
    fibPrimeLogCountBound 10 (fibPrimeCountThreshold (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := effective_fibonacci_radical_at (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ hFullOfEq _ hB) hExistence6 exponentialPolynomialHeight hStripGrowth2) hSigmaIntegral hStripGrowth2

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
