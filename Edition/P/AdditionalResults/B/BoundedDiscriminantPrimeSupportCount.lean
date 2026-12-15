/- Reading edition
States that degree d number fields ramified only at primes dividing m, with discriminant
at most M ≥ m, number at most C·M^ε for every ε > 0.
-/

module
public import P.AdditionalResults.N.NumberFieldCountingStatements

@[expose] public section

namespace CountingFields2
open NumberField Module

def GeneratorCountEstimates : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  FiniteWithCardAtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

end CountingFields2
