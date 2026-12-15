/- Reading edition
Uses the binomial expansion and divisibility of intermediate binomial coefficients by a
prime p to show that p times the carry equals aᵖ + bᵖ − (a + b)ᵖ.
-/

module

public import P.Arithmetic.F.FilteredChartTreeStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

theorem prime_mul_witt_carry : wittCarryScaleIdentity := by
  intro p hp R _ a b
  have hsum : ∑ m ∈ Finset.Ioo 0 p, ((p.choose m / p : ℕ) : R) * a ^ m * b ^ (p - m) =
      ∑ m ∈ Finset.Ioo 0 p, a ^ m * b ^ (p - m) * ((p.choose m / p : ℕ) : R) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [signedWittAddCorrection, hsum, add_pow_prime_eq' hp]
  ring

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
